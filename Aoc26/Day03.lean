import Aoc26.Basic
import Aoc26.Meta
import Std


namespace Day03

def input := load_input "day03.txt" day03

def squares (k : Nat) (forest : Array $ Array Forest) : Nat := Id.run do
  let row := forest[k]!
  let mut result := 0
  for h: f in 0 ... row.size do
    let c := row[f]
    if let Forest.Tree := c then
      for h2: f2 in f + 1 ... row.size do
        let c2 := row[f2]
        if let Forest.Tree := c2 then
          let dist := f2 - f
          if h : k + dist < forest.size then
          if h2 : f2 < (forest[k + dist]).size then
          if forest[k + dist][f] = Forest.Tree ∧ forest[k + dist][f2] = Forest.Tree then
            result := result + 1
  return result

def solve : IO Unit := do
  let s01 := (squares · input) <$> (0 ... input.size).toList |> List.sum
  IO.println $ s!"Day03: {s01} !"


end Day03
