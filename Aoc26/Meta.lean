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

namespace Day05

inductive Button
  | div : Nat -> Button
  | mul : Nat -> Button
  | append : Nat -> Button
  | subst : Char -> Char -> Button
  | backspace
  | octal
  deriving Lean.ToExpr, DecidableEq, Repr, Inhabited

declare_syntax_cat day05_
declare_syntax_cat day05

syntax:40 "[oct]" : day05_
syntax:40 "[bksp]" : day05_
syntax:40 "[" num "]" : day05_
syntax:40 "[" num "->" num "]" : day05_
syntax:40 "[*" num "]" : day05_
syntax:40 "[/" num "]" : day05_
syntax:40 day05_+ : day05

def elabDay05 : Syntax -> MetaM Button
  | `(day05_| [oct]) => pure $ Button.octal
  | `(day05_| [bksp]) => pure $ Button.backspace
  | `(day05_| [ $n:num ]) => pure $ Button.append n.getNat
  | `(day05_| [ $f:num -> $t:num ]) => pure $ Button.subst (Nat.toDigits 10 f.getNat)[0]! (Nat.toDigits 10 t.getNat)[0]!
  | `(day05_| [* $n:num]) => pure $ Button.mul n.getNat
  | `(day05_| [/ $n:num]) => pure $ Button.div n.getNat
  | _ => failure

end Day05

namespace Day06

declare_syntax_cat _day06
declare_syntax_cat day06

syntax:40 num "-" num,+ : _day06
syntax:40 _day06+ : day06

def elabDay06 : Syntax -> MetaM (Nat × List Nat)
  | `(_day06| $f:num - $cs:num,*) =>
    return (f.getNat , (cs.getElems.map (·.getNat)).toList)
  | _ => failure

end Day06

elab_rules : term
  | `(day01| $ns:num*) => do
    let nums := (·.getNat) <$> ns.toList
    return toExpr nums
  | `(day03| $_:day03fr* ) => do
    Day03.elabDay03 (<- getRef)
  | `(day05| $lst:day05_* ) => do
    toExpr <$> lst.toList.mapM (monadLift ∘ Day05.elabDay05 ∘ TSyntax.raw)
  | `(day06| $inner:_day06*) => do
    toExpr <$> inner.toList.mapM (·.raw |> Day06.elabDay06)

elab "load_input" path:str day:ident : term => do
  let contents <- IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ path.getString
  match Parser.runParserCategory (<- getEnv) day.getId contents with
    | .ok stx => elabTerm stx none
    | .error err => throwError err
