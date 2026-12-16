import Aoc26.Basic
import Aoc26.Meta

namespace Day06

def input := load_input "day06.txt" day06
#eval input

partial def sssp (source: Nat) (graph: Std.HashMap Nat (List Nat)) : Std.HashMap Nat Nat := Id.run do
  let rec f (a : Std.HashMap Nat Nat) (visited: Std.HashSet Nat) (current: Std.HashSet Nat) : Std.HashMap Nat Nat := Id.run do
    let mut current' : Std.HashSet Nat := {}
    let mut result := a
    if current.isEmpty then return result
    for current in current do
      if visited.contains current then continue
      let next := graph[current]!
      for c' in next do
        current' := current'.insert c'
      let dist := result[current]!
      result := next.foldl (λ(a : Std.HashMap Nat Nat) next => a.alter next (some <| ·.elim (dist + 1) (min (dist + 1)))) result
    return f result (visited.union current) (current'.diff visited)
  return f (Std.HashMap.ofArray #[(source, 0)]) {} {source}



def solve : IO Unit := do
  let mut graph : Std.HashMap Nat (List Nat) := {}
  for (s, to) in input do
    graph := graph.insertIfNew s []
    let current := graph[s]!
    graph := graph.insert s (current ++ to)
    for t in to do
      graph := graph.insertIfNew t []
      let current := graph[t]!
      if ¬current.contains s then graph := graph.insert t (current ++ [s])
  let corners := graph.iter.filter (λ (_, v) => v.length = 2) |> Std.Iter.toList
  dbg_trace corners
  let sssp1 := sssp corners[0]!.fst graph
  let sssp2 := sssp corners[1]!.fst graph
  let sssp3 := sssp corners[2]!.fst graph
  let sssp4 := sssp corners[3]!.fst graph
  let result := sssp1.filter (λ k v => [sssp2, sssp3, sssp4].all (·[k]! = v)) |> Std.HashMap.toList
  IO.println s!"corners: {corners}"
  IO.println s!"result: {result}"
  let start := 1
  IO.println s!"sssp: {(sssp start graph).toList}"

#eval solve

def resolve (id : Nat) : Option $ Nat × Nat := do
  let mut graph : Std.HashMap Nat (List Nat) := {}
  for (s, to) in input do
    graph := graph.insertIfNew s []
    let current := graph[s]!
    graph := graph.insert s (current ++ to)
    for t in to do
      graph := graph.insertIfNew t []
      let current := graph[t]!
      if ¬current.contains s then graph := graph.insert t (current ++ [s])
  let sssp1 := sssp 1 graph |> (·[id]!)
  let sssp2 := sssp 2 graph |> (·[id]!)
  let sssp3 := sssp 3 graph |> (·[id]!)
  let mut result := .none
  for x_cand in 0 ...= sssp1 * 2 do
    let x_cand : Int := x_cand - sssp1
    let y_cand : Int := sssp1 - x_cand.natAbs
    for c in [-1, 1] do
      let y_cand := c * y_cand
      let x := 47 + x_cand
      let y := 30 + y_cand
      if ((x - 29).natAbs + (y - 59).natAbs) = sssp2 ∧ ((x - 56).natAbs + (y - 35).natAbs)  = sssp3 ∧ (y_cand = 0 ∨ x_cand = 0) then
        result := dbgTrace "found!" (λ _ => .some (x.natAbs, y.natAbs))
  result


def solve2 : IO Unit := do
  let mut graph : Std.HashMap Nat (List Nat) := {}
  for (s, to) in input do
    graph := graph.insertIfNew s []
    let current := graph[s]!
    graph := graph.insert s (current ++ to)
    for t in to do
      graph := graph.insertIfNew t []
      let current := graph[t]!
      if ¬current.contains s then graph := graph.insert t (current ++ [s])
  let corners := graph.iter.filter (λ (_, v) => v.length = 2) |> Std.Iter.toList
  let corner1 := corners[0]!.fst
  let corner2 := corners.tail.filter (λ (id, _) => (sssp (id) graph)[corner1]! =  40) |> (·.map (·.fst))
  dbg_trace corner1
  dbg_trace corner2
  let adjusted := [(1), (2), (3), (2026)].map (λ (id : Nat ) =>
    let sssp1 := sssp corner1 graph |> (·[id]!)
    let sssp2 := sssp corner2[0]! graph |> (·[id]!)
    let sssp3 := sssp corner2[1]! graph |> (·[id]!)
    let xd := sssp1 + sssp2 - 40
    let yd := sssp1 + sssp3 - 40
    (xd, yd))
  dbg_trace adjusted
  let coeffs : Vector (Vector Rat 3) 3 := ⟨ adjusted.take 3 |> λ l => l.toArray.map (λ (x, y) => #v[x, y, 1]), by simp [adjusted] ⟩
  let vals : Vector (Vector Rat 2) 3 := #v[
    #v[47, 30],
    #v[29, 59],
    #v[56, 35],
  ]
  let solution := gauss coeffs vals
  let oldPoint := adjusted[3]!
  let newPoint := (solution[0][0] * oldPoint.1 + solution[1][0] * oldPoint.2 + solution[2][0], solution[0][1] * oldPoint.1 + solution[1][1] * oldPoint.2 + solution[2][1])
  dbg_trace solution.toList.map (·.toList)
  dbg_trace newPoint

#eval solve2

/-

[(47, 30), (29, 59), (56, 35)] = A [(8, 26), (66, 62), (18, 8)] + b

-/

end Day06
