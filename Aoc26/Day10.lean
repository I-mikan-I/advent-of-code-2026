import Aoc26.Basic
import Aoc26.Meta

namespace Day10

def input := load_input "day10.txt" day10

def sssp (source: Id) (adjs: Std.TreeMap Id (List (Id × Direction))) : Std.TreeMap Id Nat := Id.run do
  let mut dists : Std.TreeMap Id Nat := Std.TreeMap.ofList [(source, 0)]
  for _ in adjs.keys do
    for h: node in adjs.keys do
      if h2: ¬dists.contains node then continue else
      let dist := dists[node]'(by grind)
      let neighbors := adjs[node]'(by grind)
      for n in neighbors do
        let new_dist := dist + 1
        dists := dists.alter n (λ d => match d with
          | .some d => .some (min d new_dist)
          | .none => .some new_dist)
  return dists

def part01 := Id.run do
  let mut result := 1
  for f in input do
    let mut t := 0
    for begin in f.begin do
      let s3p := sssp begin f.adjs
      for shelter in f.shelters do
        if let .some d := s3p.get? shelter then
          t := t + d
    result := result * t
  result

abbrev Cache := Std.HashMap (List Id) (Nat)

abbrev CacheM α := OptionT (StateM Cache) α

partial def shortest_shared (f : Field) (positions: List Id) (depth : Nat) (lowerBounds: List (Std.TreeMap Id Nat)) : CacheM (List Direction) := do
  if positions = f.shelters then return []
  if let .some r := (<- get).get? positions then
    if r >= depth then failure
  for (lower, pos) in lowerBounds.zip positions do
    match lower.get? pos with
    | some d => if d > depth then failure
    | none   => failure
  modify (·.insert positions depth)
  if depth = 0 then failure
  if positions.any (λ id => ¬ f.adjs.contains id) then failure else
  for direction in [Direction.l, .r, .u, .d] do
    let update :=
        (λ id : Id => (((f.adjs.get? id)).bind (λ ls : List (Day10.Id × Day10.Direction) => (ls.find? (λ ((_, dir) : Day10.Id × Day10.Direction) => dir = direction)))).map (fun e => e.1) |> (·.getD id))
    let options_each := positions.map (update)
    if options_each = positions then continue
    let result: Option (List Direction) <- (shortest_shared f options_each (depth - 1) lowerBounds).run
    if let .some previous := result then
      return (direction :: previous)
  failure

def part02 := Id.run do
  let mut result := 1
  let mut next := false
  for f in input do
    let lowerBounds := f.shelters.map (fun id => (sssp id f.adjs))
    let startLB := (lowerBounds.zip f.shelters |> List.filterMap (fun ((lower, pos) : Std.TreeMap Id Nat × Id) => lower.get? pos) |> List.max?).getD 0
    for i in startLB ... 10000 do
      if next then next := false break
      let goal := f.begin
      let r := (shortest_shared f goal i lowerBounds).run {}
      if let (.some res, _) := r then
        result := result * res.length
        next := true
        continue
  return result

def solve : IO Unit :=
  IO.println s!"Day10: {part01} and {repr part02}!"
end Day10
