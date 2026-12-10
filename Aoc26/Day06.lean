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
  let corners := graph.iter.filter (λ (k, v) => v.length = 2) |> Std.Iter.toList
  let sssp1 := sssp corners[0]!.fst graph
  let sssp2 := sssp corners[1]!.fst graph
  let sssp3 := sssp corners[2]!.fst graph
  let sssp4 := sssp corners[3]!.fst graph
  let result := sssp1.filter (λ k v => [sssp2, sssp3, sssp4].all (·[k]! = v)) |> Std.HashMap.toList
  IO.println s!"corners: {corners}"
  IO.println s!"result: {result}"
  let start := 1
  IO.println s!"sssp: {(sssp start graph).toList}"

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
  let sssp1 := sssp 1 graph
  let sssp2 := sssp 2 graph
  let sssp3 := sssp 3 graph
  IO.println s!"distances: {sssp1[2026]!} {sssp2[2026]!} {sssp3[2026]!}"
  let start := 1

#eval solve2

end Day06
