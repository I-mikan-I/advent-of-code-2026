import Lean
import Lean.Elab
import Lean.Meta

open Lean Elab Meta Term

declare_syntax_cat signedNum
syntax (name := signedNumPos) num : signedNum
syntax (name := signedNumNeg) "-"num : signedNum

@[macro signedNumPos, macro signedNumNeg] def expandSignedNumPos : Macro
  | `(signedNum| $n:num) => do return <- `($n)
  | `(signedNum| -$n:num) => do return <- `(-$n)
  | _ => Macro.throwUnsupported

declare_syntax_cat day01
syntax:40 (num)+: day01

macro "mk_char_parser " name:ident c:char : command => do
  let fmtName := mkIdent (name.getId ++ `formatter)
  let parName := mkIdent (name.getId ++ `parenthesizer)
  `(def $name : Parser.Parser :=
    Parser.withAntiquot (Parser.mkAntiquot $(quote name.getId.toString) $(quote name.getId))
    { fn := (Parser.chFn $c)}
    @[combinator_formatter $name]
    def $fmtName : PrettyPrinter.Formatter :=
      PrettyPrinter.Formatter.visitAtom Name.anonymous
    @[combinator_parenthesizer $name]
    def $parName : PrettyPrinter.Parenthesizer :=
      PrettyPrinter.Parenthesizer.visitToken)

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

namespace Day10

declare_syntax_cat day10
declare_syntax_cat _day10
declare_syntax_cat __day10
declare_syntax_cat ___day10
declare_syntax_cat field
declare_syntax_cat sep2
declare_syntax_cat sep1

mk_char_parser dot '.'
mk_char_parser nl '\n'
mk_char_parser pound '#'
mk_char_parser S 'S'
mk_char_parser _at '@'

syntax:20 pound : __day10
syntax:20 dot : __day10
syntax:20 S : __day10
syntax:20 _at : __day10
syntax:20 (noWs nl noWs nl) : sep2
syntax:20 (noWs nl) : sep1
syntax:20 __day10 (noWs __day10)* : _day10
syntax:20 _day10 (atomic(noWs nl _day10))* : field
syntax:20 field (atomic(noWs nl noWs nl field))* : ___day10
syntax:20 (___day10) : day10

abbrev Id := Nat

inductive Direction where
  | l
  | r
  | u
  | d
deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

instance : Quote Direction where
  quote x :=
    match x with
      | .l => mkIdent (``Direction.l)
      | .r => mkIdent (``Direction.r)
      | .u => mkIdent (``Direction.u)
      | .d => mkIdent (``Direction.d)

instance : Coe (Id × Direction) Id where
  coe a := a.fst

structure Field where
  adjs : Std.TreeMap Id (List (Id × Direction))
  shelters : List Id
  begin: List Id
deriving Repr, Inhabited

def elabDay10 : Syntax -> MetaM (Syntax)
  | `(___day10|$f1:field $[$_$_$f:field]*) => do
    let fields <- OptionT.run do
      let fields <- (#[f1] ++ f).mapM (
      fun s => match s with
        | `(field| $r1:_day10 $[$_$rows:_day10]*) =>
          (#[r1] ++ rows).mapM (
            fun s => match s with
              | `(_day10|$t1:__day10 $[$t:__day10]*) =>
                pure $ (#[t1] ++ t).map (·.raw.getSubstring?.get!.toString.toList[0]!)
              | _ => failure
          )
        | _ => failure
      )
      return fields
    if h: fields.isNone then failure else
    let fields := fields.get (by grind [Option.isSome_eq_false_iff])
    let fields := fields.map (fun f => Id.run do
      let mut id := 0
      let mut shelters := []
      let mut begin := []
      let mut adjs := {}
      let mut idp : Std.HashMap (Int × Int) Id := {}

      for h: r in 0 ... f.size do
        let row := f[r]
        for h2 : c in 0 ... row.size do
          let ch := row[c]
          if ch = '#' then continue
          for (r', c', dir, dir') in [(Int.ofNat r - 1, Int.ofNat c, Direction.d, Direction.u), (r, c - 1, Direction.r, Direction.l)] do
            if let .some i := idp.get? (r', c') then
              adjs := adjs.alter i (match · with | .some ls => Option.some ([(id, dir)] ++ ls) | .none => .some [(id, dir)])
              adjs := adjs.alter id (match · with | .some ls => Option.some ([(i, dir')] ++ ls) | .none => .some [(i, dir')])
          if ch = 'S' then shelters := [id] ++ shelters
          if ch = '@' then begin := [id] ++ begin
          idp := idp.insert (r, c) id
          id := id + 1


      return Field.mk adjs shelters begin
    )
    let res <- `([$(Syntax.TSepArray.ofElems (<- fields.mapM (λ f =>
      `(Day10.Field.mk (Std.TreeMap.ofList $(quote f.adjs.toList)) $(quote f.shelters) $(quote f.begin))
      ))),*])
    return res
  | _ => failure

end Day10

namespace Day11

declare_syntax_cat day11
declare_syntax_cat instr
declare_syntax_cat d11expr
declare_syntax_cat d11cond

syntax:20 "if" "acc" "<" signedNum : d11cond
syntax:20 "if" "acc" ">" signedNum : d11cond
syntax:20 "acc" "+" signedNum (d11cond)? : d11expr
syntax:20 signedNum "-" "acc" (d11cond)? : d11expr
syntax:20 "acc" "=" d11expr : instr
syntax:20 (instr)+ : day11
partial def elabDay11 : Syntax -> TermElabM Expr
  | `(instr| acc = $e:d11expr) => do
    elabDay11 e.raw
  | `(d11cond| if acc < $n:signedNum) => do
    let num <- elabTerm n (some (.const ``Int []))
    return mkApp4 (.const ``LT.lt [0]) (.const ``Int []) (.const ``Int.instLTInt []) (.bvar 0) num
  | `(d11cond| if acc > $n:signedNum) => do
    let num <- elabTerm n (some (.const ``Int []))
    return mkApp4 (.const ``GT.gt [0]) (.const ``Int []) (.const ``Int.instLTInt []) (.bvar 0) num
  | `(d11expr| acc + $n:signedNum $[$cond:d11cond]?) => do
    withLocalDecl `acc BinderInfo.default (.const ``Int []) fun a => do
      let c <- if let .some stx := cond then
        elabDay11 stx.raw else
        pure (mkConst ``True)
      let sum <- mkAppM ``HAdd.hAdd #[a, (<- elabTerm n (some (.const ``Int [])))]
      let body <- mkAppM ``ite #[c.instantiate1 a, sum, a]
      mkLambdaFVars #[a] body
  | `(d11expr| $n:signedNum - acc $[$cond:d11cond]?) => do
    withLocalDecl `acc BinderInfo.default (.const ``Int []) fun a => do
      let c <- if let .some stx := cond then
        elabDay11 stx.raw else
        pure (mkConst ``True)
      let sum <- mkAppM ``HSub.hSub #[(<- elabTerm n (some (.const ``Int []))), a]
      let body <- mkAppM ``ite #[c.instantiate1 a, sum, a]
      mkLambdaFVars #[a] body
  | `(day11| $i:instr*) => do
    let instrs <- i.mapM elabDay11
    withLocalDecl `acc BinderInfo.default (.const ``Int []) fun a => do
      let body := instrs.foldl (fun accc f => mkApp f accc) a
      mkLambdaFVars #[a] body
  | _ => throwUnsupportedSyntax

end Day11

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
  | `(day10| $inner:___day10) => do
    let e <-(Day10.elabDay10 inner.raw)
    elabTerm e .none
  | `(day11| $_:instr*) => do
    Day11.elabDay11 (<- getRef)

elab "load_input" path:str day:ident : term => do
  let contents <- IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ path.getString
  match Parser.runParserCategory (<- getEnv) day.getId contents with
    | .ok stx => elabTerm stx none
    | .error err => throwError err
