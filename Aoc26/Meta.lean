import Lean
import Lean.Elab
import Lean.Meta

open Lean Elab Meta Term

declare_syntax_cat day01
syntax:40 (num)+: day01

namespace Day03
declare_syntax_cat day03
declare_syntax_cat day03fr


def forestRow : Parser.Parser :=
  ( { fn := Parser.rawFn (Parser.takeWhile1Fn (fun c => c == '#' || c == '.') "expected row") (trailingWs := true) })

@[combinator_formatter forestRow]
def forestRow.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

@[combinator_parenthesizer forestRow]
def forestRow.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

syntax:40 forestRow : day03fr
syntax:40 day03fr+ : day03

#print Lean.TSyntax

inductive Forest
  | Empty
  | Tree
  deriving Lean.ToExpr, DecidableEq, Repr, Inhabited

partial def elabDay03 : Syntax -> MetaM Expr
  | `(day03| $rows:day03fr*) => do
    let result := rows.map (λ s => s.raw[0].getAtomVal.toList |> List.map (match · with | '#' => Forest.Tree | _ => Forest.Empty) |> List.toArray)
    return toExpr result
  | _ => failure

end Day03

elab_rules : term
  | `(day01| $ns:num*) => do
    let nums := (·.getNat) <$> ns.toList
    return toExpr nums
  | `(day03| $_:day03fr* ) => do
    Day03.elabDay03 (<- getRef)

elab "load_input" path:str day:ident : term => do
  let contents <- IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ path.getString
  match Parser.runParserCategory (<- getEnv) day.getId contents with
    | .ok stx => elabTerm stx none
    | .error err => throwError err
