import Aoc26.Basic
import Aoc26.Meta

namespace Day06

def input := load_input "day06.txt" day06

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



def part01 : (Nat × Nat) := Id.run do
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
  let sssp1 := sssp corners[0]!.fst graph
  let sssp2 := sssp corners[1]!.fst graph
  let sssp3 := sssp corners[2]!.fst graph
  let sssp4 := sssp corners[3]!.fst graph
  return (sssp1.filter (λ k v => [sssp2, sssp3, sssp4].all (·[k]! = v)) |> Std.HashMap.toList)[0]!

def part02 : (Nat × Nat) := Id.run do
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
  let adjusted := [(1), (2), (3), (2026)].map (λ (id : Nat ) =>
    let sssp1 := sssp corner1 graph |> (·[id]!)
    let sssp2 := sssp corner2[0]! graph |> (·[id]!)
    let sssp3 := sssp corner2[1]! graph |> (·[id]!)
    let xd := sssp1 + sssp2 - 40
    let yd := sssp1 + sssp3 - 40
    (xd, yd))
  let coeffs : Vector (Vector Rat 3) 3 := ⟨ adjusted.take 3 |> λ l => l.toArray.map (λ (x, y) => #v[x, y, 1]), by simp [adjusted] ⟩
  let vals : Vector (Vector Rat 2) 3 := #v[
    #v[47, 30],
    #v[29, 59],
    #v[56, 35],
  ]
  let solution := (gauss coeffs vals).2
  let oldPoint := adjusted[3]!
  let newPoint := (solution[0][0] * oldPoint.1 + solution[1][0] * oldPoint.2 + solution[2][0], solution[0][1] * oldPoint.1 + solution[1][1] * oldPoint.2 + solution[2][1])
  return (newPoint.1.floor.toNat, newPoint.2.floor.toNat)


def solve : IO Unit := do
  let sol1 := part01
  let sol2 := part02
  IO.println s!"Day06: {sol1} and {sol2}!"

end Day06
