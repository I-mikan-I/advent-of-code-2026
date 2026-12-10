import Aoc26.Basic
import Aoc26.Meta

namespace Day06

def input := load_input "day06.txt" day06
#eval input

partial def sssp (source: Nat) (graph: Std.HashMap Nat (List Nat)) : Std.HashMap Nat Nat := Id.run do
  let rec f (a : Std.HashMap Nat Nat) (visited: Std.HashSet Nat) (current: Nat) : (Std.HashSet Nat × Std.HashMap Nat Nat) := Id.run do
    let visited := visited.insert current
    let next := graph[current]!
    let dist := a[current]!
    let result := next.foldl (λ(a : Std.HashMap Nat Nat) next => a.alter next (some <| ·.elim (dist + 1) (min (dist + 1)))) a
    let result := next.foldl (λ (visited, a) next => if visited.contains next then (visited, a) else f a visited next) (visited, result)
    return result
  return f (Std.HashMap.ofArray #[(source, 0)]) {} source |> Prod.snd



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

#eval solve

end Day06
