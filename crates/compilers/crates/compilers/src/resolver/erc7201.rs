//! ERC-7201 namespaced storage layout discovery.

use super::parse::SolParser;
use alloy_primitives::{U256, keccak256};
use foundry_compilers_artifacts::solc::{Storage, StorageLayout, StorageType};
use foundry_compilers_core::error::SolcError;
use solar::sema::{
    CompilerRef, Gcx, hir,
    interface::{config::CompilerStage, source_map::FileName},
    output::{StorageEncoding, StorageLayoutEntry, StorageLayoutOutput},
};
use std::{collections::BTreeMap, ops::ControlFlow, path::Path};

/// `Storage` requires a solc AST ID, which has no equivalent in Solar HIR.
const UNAVAILABLE_AST_ID: u64 = 0;

/// An ERC-7201 namespace and its solc-compatible storage layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Erc7201StorageLayout {
    /// The namespace identifier from the `@custom:storage-location` annotation.
    pub namespace: String,
    /// The fully qualified contract name that declares the namespace.
    pub contract: String,
    /// The namespace fields laid out from its ERC-7201 root.
    pub layout: StorageLayout,
}

impl SolParser {
    /// Returns ERC-7201 namespaces declared by a Solidity contract and its linearized bases.
    pub fn erc7201_storage_layouts(
        &mut self,
        target_path: &Path,
        target_name: Option<&str>,
    ) -> crate::Result<Vec<Erc7201StorageLayout>> {
        self.compiler.enter_mut(|compiler| {
            ensure_analysis(compiler)?;

            let gcx = compiler.gcx();
            let contract_id = target_contract(gcx, target_path, target_name)?;
            let contract = gcx.hir.contract(contract_id);
            let bases = if contract.linearized_bases.is_empty() {
                std::slice::from_ref(&contract_id)
            } else {
                contract.linearized_bases
            };
            let mut layouts = Vec::new();
            for &base_id in bases.iter().rev() {
                let contract = gcx.contract_fully_qualified_name(base_id).to_string();
                for struct_id in
                    gcx.hir.contract(base_id).items.iter().filter_map(hir::ItemId::as_struct)
                {
                    let strukt = gcx.hir.strukt(struct_id);
                    let Some(namespace) = namespace(gcx, strukt) else { continue };
                    let slot = root(&namespace);
                    let contract_label = format!("{contract} [erc7201:{namespace}]");
                    layouts.push(Erc7201StorageLayout {
                        namespace,
                        contract: contract.clone(),
                        layout: convert_layout(
                            gcx.storage_layout_for_struct(struct_id, slot),
                            &contract_label,
                        )?,
                    });
                }
            }
            Ok(layouts)
        })
    }
}

fn ensure_analysis(compiler: &mut CompilerRef<'_>) -> crate::Result<()> {
    match compiler.gcx().stage() {
        Some(CompilerStage::Analysis) => return analysis_result(compiler),
        Some(CompilerStage::Parsing) => {
            let Ok(ControlFlow::Continue(())) = compiler.lower_asts() else {
                return Err(SolcError::msg("failed to lower Solidity sources for ERC-7201 layout"));
            };
        }
        Some(CompilerStage::Lowering) => analysis_result(compiler)?,
        _ => return Err(SolcError::msg("Solidity sources were not parsed for ERC-7201 layout")),
    }
    let Ok(ControlFlow::Continue(())) = compiler.analysis() else {
        return Err(SolcError::msg("failed to analyze Solidity sources for ERC-7201 layout"));
    };
    analysis_result(compiler)
}

fn analysis_result(compiler: &CompilerRef<'_>) -> crate::Result<()> {
    if compiler.sess().dcx.has_errors().is_ok() {
        Ok(())
    } else {
        Err(SolcError::msg("Solidity analysis failed for ERC-7201 layout"))
    }
}

fn target_contract(
    gcx: Gcx<'_>,
    target_path: &Path,
    target_name: Option<&str>,
) -> crate::Result<hir::ContractId> {
    let mut matches = gcx.hir.contract_ids().filter(|&id| {
        let contract = gcx.hir.contract(id);
        target_name.is_none_or(|name| contract.name.as_str() == name)
            && matches!(
                &gcx.hir.source(contract.source).file.name,
                FileName::Real(path) if path == target_path
            )
    });
    let Some(contract_id) = matches.next() else {
        return Err(SolcError::msg(format!(
            "no Solidity contract found at {}",
            target_path.display()
        )));
    };
    if matches.next().is_some() {
        return Err(SolcError::msg(format!(
            "multiple Solidity contracts found at {}; specify a contract name",
            target_path.display()
        )));
    }
    Ok(contract_id)
}

fn namespace(gcx: Gcx<'_>, strukt: &hir::Struct<'_>) -> Option<String> {
    gcx.natspec_doc_comments(strukt.doc).iter().find_map(|item| {
        let hir::NatSpecKind::Custom { name } = item.kind else { return None };
        if name.name.as_str() != "storage-location" {
            return None;
        }
        let (formula, namespace) = item.content().trim().split_once(':')?;
        (formula == "erc7201"
            && !namespace.is_empty()
            && !namespace.chars().any(char::is_whitespace))
        .then(|| namespace.to_string())
    })
}

fn root(namespace: &str) -> U256 {
    let inner = U256::from_be_bytes(keccak256(namespace).0).wrapping_sub(U256::from(1));
    U256::from_be_bytes(keccak256(inner.to_be_bytes::<32>()).0) & !U256::from(0xff)
}

fn convert_layout(
    layout: StorageLayoutOutput,
    contract_label: &str,
) -> crate::Result<StorageLayout> {
    let storage =
        layout.storage.into_iter().map(|entry| convert_entry(entry, contract_label)).collect();
    let types = layout
        .types
        .unwrap_or_default()
        .into_iter()
        .map(|(key, storage_type)| -> crate::Result<_> {
            let mut other = BTreeMap::new();
            if let Some(base) = storage_type.base {
                other.insert("base".to_string(), serde_json::Value::String(base));
            }
            if !storage_type.members.is_empty() {
                let members = storage_type
                    .members
                    .into_iter()
                    .map(|member| convert_entry(member, contract_label))
                    .collect::<Vec<_>>();
                other.insert("members".to_string(), serde_json::to_value(members)?);
            }
            let encoding = match storage_type.encoding {
                StorageEncoding::Inplace => "inplace",
                StorageEncoding::Mapping => "mapping",
                StorageEncoding::DynamicArray => "dynamic_array",
                StorageEncoding::Bytes => "bytes",
            };
            Ok((
                key,
                StorageType {
                    encoding: encoding.to_string(),
                    key: storage_type.key,
                    label: storage_type.label,
                    number_of_bytes: storage_type.number_of_bytes,
                    value: storage_type.value,
                    other,
                },
            ))
        })
        .collect::<crate::Result<_>>()?;
    Ok(StorageLayout { storage, types })
}

fn convert_entry(entry: StorageLayoutEntry, contract_label: &str) -> Storage {
    Storage {
        ast_id: UNAVAILABLE_AST_ID,
        contract: contract_label.to_string(),
        label: entry.label,
        offset: entry.offset as i64,
        slot: entry.slot,
        storage_type: entry.r#type,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use solar::sema::interface::config::CompileOpts;
    use std::path::PathBuf;

    fn parser_with_source(source: &str) -> (SolParser, PathBuf) {
        let path = PathBuf::from("test.sol");
        let mut compiler =
            solar::sema::Compiler::new(SolParser::session_with_opts(CompileOpts::default()));
        compiler.enter_mut(|compiler| {
            let mut parser = compiler.parse();
            let file = compiler.sess().source_map().new_source_file(path.clone(), source).unwrap();
            parser.add_file(file);
            parser.parse();
        });
        (SolParser { compiler }, path)
    }

    #[test]
    fn extracts_and_converts_layouts() {
        let source = r#"
            /// @custom:storage-location erc7201:ignored.file
            struct FileStorage { uint256 ignored; }

            contract Base {
                struct Inner { uint256 value; }

                /// @custom:storage-location erc7201:example.base
                struct BaseStorage {
                    address owner;
                    bool paused;
                    mapping(uint256 => Inner) records;
                    Inner[2] values;
                }
            }

            contract Child is Base {
                /// @custom:storage-location erc7201:example.child
                struct ChildStorage { uint128 low; uint128 high; }

                /// @custom:storage-location erc9999:future.formula
                struct FutureStorage { uint256 value; }

                /// @custom:storage-location erc7201:invalid namespace
                struct InvalidStorage { uint256 value; }
            }
        "#;
        let (mut parser, path) = parser_with_source(source);
        let layouts = parser.erc7201_storage_layouts(&path, Some("Child")).unwrap();
        assert_eq!(layouts.len(), 2);
        assert_eq!(layouts[0].namespace, "example.base");
        assert_eq!(layouts[0].contract, "test.sol:Base");
        assert_eq!(layouts[1].namespace, "example.child");
        assert_eq!(layouts[1].contract, "test.sol:Child");

        let base = &layouts[0];
        assert_eq!(
            format!("{:#066x}", root("example.base")),
            "0x2660457b0956f021f4bdfced65d68d57be691404dbfc3e57e1a5a4192a415200"
        );
        assert_eq!(base.layout.storage[0].slot, root("example.base").to_string());
        assert_eq!(base.layout.storage[1].offset, 20);
        assert_eq!(base.layout.storage[0].contract, "test.sol:Base [erc7201:example.base]");
        assert!(base.layout.storage.iter().all(|entry| entry.ast_id == UNAVAILABLE_AST_ID));
        assert!(base.layout.types.contains_key("t_address"));
        assert!(base.layout.types.keys().all(|key| !key.starts_with("t_erc7201(")));
        for entry in &base.layout.storage {
            assert!(base.layout.types.contains_key(&entry.storage_type));
        }
        for storage_type in base.layout.types.values() {
            if let Some(key) = &storage_type.key {
                assert!(base.layout.types.contains_key(key));
            }
            if let Some(value) = &storage_type.value {
                assert!(base.layout.types.contains_key(value));
            }
            if let Some(base_key) = storage_type.other.get("base").and_then(|value| value.as_str())
            {
                assert!(base.layout.types.contains_key(base_key));
            }
            if let Some(members) = storage_type.other.get("members") {
                for member in serde_json::from_value::<Vec<Storage>>(members.clone()).unwrap() {
                    assert_eq!(member.ast_id, UNAVAILABLE_AST_ID);
                    assert_eq!(member.contract, "test.sol:Base [erc7201:example.base]");
                    assert!(base.layout.types.contains_key(&member.storage_type));
                }
            }
        }

        // Analysis is one-shot, but this query must be reusable after it completes.
        assert_eq!(parser.erc7201_storage_layouts(&path, Some("Child")).unwrap(), layouts);
    }

    #[test]
    fn preserves_duplicate_namespaces_for_caller_policy() {
        let source = r#"
            contract Base {
                /// @custom:storage-location erc7201:example.duplicate
                struct BaseStorage { uint256 value; }
            }
            contract Child is Base {
                /// @custom:storage-location erc7201:example.duplicate
                struct ChildStorage { address value; }
            }
        "#;
        let (mut parser, path) = parser_with_source(source);
        let layouts = parser.erc7201_storage_layouts(&path, Some("Child")).unwrap();
        assert_eq!(layouts.len(), 2);
        assert!(layouts.iter().all(|layout| layout.namespace == "example.duplicate"));
    }
}
