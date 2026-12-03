import Lean
import Lean.Elab
import Lean.Meta

open Lean Elab Meta Term

declare_syntax_cat day01

syntax:40 (num)+: day01

elab_rules : term
  | `(day01| $ns:num*) => do
    let nums := (·.getNat) <$> ns.toList
    return toExpr nums


elab "load_input" path:str day:ident : term => do
  let contents <- IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ path.getString
  match Parser.runParserCategory (<- getEnv) day.getId contents with
    | .ok stx => elabTerm stx none
    | .error err => throwError err
