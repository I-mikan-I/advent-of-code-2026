import Aoc26.Meta
import Aoc26.Basic

namespace Day07
def input2 := load_input "day07.txt" day07
def input: Std.HashMap String (List Expr) := input2.foldl (λ s (k, v) => s.insert k ((s.getD k []).append [v])) {}
#eval input


abbrev CacheM := StateM (Std.HashMap String (Int × Int))

partial def cached (ident: String) : CacheM (Option (Int × Int)) := do
  OptionT.run do
    let s <- get
    let exprs <- OptionT.mk (pure input[ident]?)
    let res <- match s.get? ident with
        |.some v => OptionT.mk (pure v)
        |.none =>
            let res : List (Option (Int × Int)) := exprs.map (λ e => match e with
              | .const n1 n2 => .some (n1, n2)
              | .between l r => do
                  let (x1, y1) <- s[l]?
                  let (x2, y2) <- s[r]?
                  (min x1 x2 + (max x1 x2 - min x1 x2) / 2, min y1 y2 + (max y1 y2 - min y1 y2) / 2)
              | .offset e x y =>  do
                  let (x1, y1) <- s[e]?
                  (x1 + x, y1 + y)
              | .across l v => do
                  let (x1, y1) <- s[l]?
                  let (x2, y2) <- s[v]?
                  let xd := x2 - x1
                  let yd := y2 - y1
                  (x2 + xd, y2 + yd)
            )
            let res := (res.find? (λ o => o.isSome)).getD .none
            OptionT.mk (pure res)
    modify (·.insert ident res)
    for (other, e2s) in input do
      if e2s.any (fun l => exprs.any (λ r => l = r)) then
        modify (·.insert other res)
    let res <- OptionT.mk (pure res)
    return res

def solved := ((input.keys.mapM cached).run {}).snd

#check solved
#eval solved

def part02 : IO Unit := do

  let x := do
    let mut result : Option (Int × Int) := .none
    for i in 0 ... 10000 do
      let mut prev : Std.HashMap String (Int × Int) <- get
      for k in input.keys do
        result <- cached k
      let next <- get
      if next.size = prev.size then dbg_trace s!"breaking after {i} iterations" break
    cached "X"
  let x := (x.run {}).fst
  IO.println s!"x: {x.toList}"

  let inverted := Std.HashSet.ofList (solved.values)
  for (r, c) in solved.values do
    if [(-1, -1), (-1, 1), (1, -1), (1, 1)].all (λ (r', c') => inverted.contains (r + r', c + c')) then
      IO.println s!"Candidate at {r},{c}"

#eval part02

def solve :IO Unit := do
  IO.println s!"{repr input2}"

end Day07
