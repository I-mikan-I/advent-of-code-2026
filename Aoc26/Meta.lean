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

namespace Day07

declare_syntax_cat _day07
declare_syntax_cat day07

syntax:40 ident "is" "at" num "," num : _day07
syntax:40 ident "is" "between" ident "and" ident : _day07
syntax:40 ident "is" ("+" <|> "-") num (",+" <|> ",-")num "from" ident : _day07
syntax:40 _day07* : day07

abbrev Id := Nat

inductive Expr where
  | const: Nat -> Nat -> Expr
  | between: Id -> Id -> Expr
  | offset: Id -> Int -> Int -> Expr
deriving Lean.ToExpr, DecidableEq, Repr, Inhabited

@[reducible]
def ElabState m α := StateT (Std.HashMap String Id × Id) m α

namespace ElabState
variable [Monad m]
variable {e : ElabState m α}

def getId (s : String) : ElabState m Id := do
  let state <- get
  let ⟨ h, next ⟩ := state
  match h.get? s with
    | .some id => return id
    | .none =>
      set ( h.insert s next, next + 1 )
      return next

end ElabState

open ElabState in
def elabDay07 : Syntax -> (ElabState MetaM (List (Id × Expr)))
  | `(_day07| $var:ident is at $n:num , $k:num) => do
    let e := Expr.const n.getNat k.getNat
    let id <- ElabState.getId var.getId.toString
    return  [(id, e)]
  | `(_day07| $var:ident is between $l:ident and $r:ident) => do
    let e := Expr.between (<- getId l.getId.toString) (<- getId r.getId.toString)
    return  [(<- getId var.getId.toString, e)]
  | `(_day07| $var:ident is $p $x:num $p2 $y:num from $s:ident) => do
    let x := x.getNat |> Int.ofNat |> (λ n => if p.raw.getKind = `token.«-» then -n else n)
    let y := y.getNat |> Int.ofNat |> (λ n => if p2.raw.getKind = `token.«,-» then -n else n)
    let e := .offset (<- getId s.getId.toString) x y
    return  [((<- getId var.getId.toString), e)]
  | _ => failure

end Day07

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
  | `(day07| $inner:_day07*) => do
    let e := StateT.run ( inner.toList.mapM (·.raw |> Day07.elabDay07)) ({}, 0)
    let e <- e
    let lst := e.1.foldl (λ a s => List.append a s) {}
    let mapping := e.2.1
    let mapping <- `( $(<- (toExpr mapping.toList |> exprToSyntax)))
    let mapping <- `( Std.HashMap.ofList $mapping)
    elabTerm (<- `( ($(<- (toExpr (lst) |> exprToSyntax)), $mapping))) none

elab "load_input" path:str day:ident : term => do
  let contents <- IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ path.getString
  match Parser.runParserCategory (<- getEnv) day.getId contents with
    | .ok stx => elabTerm stx none
    | .error err => throwError err
