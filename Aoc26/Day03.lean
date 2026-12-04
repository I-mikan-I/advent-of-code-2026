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

abbrev Coord := Nat × Nat

def possibility : Coord -> Coord -> (Coord × Coord)
  | (r, c), (r2, c2) =>
    let d_r := max r r2 - min r r2
    let d_c := max c c2 - min c c2
    if c2 <= c then
      ((r2 + d_c, c2 + d_r), (r + d_c, c + d_r))
    else ((9999, 9999), (9999, 9999))



def part02 : Nat := Id.run do
  let mut candidates : List Coord := {}
  let mut result := 0
  for _h: i in 0 ... input.size do
    for _h2: k in 0 ... input[i].size do
      if input[i][k] = Forest.Tree then
        for candidate in candidates do
          let ((r, c), (r2, c2)) := possibility candidate (i, k)
            if _h3: r < input.size ∧ r2 < input.size then
            if _h4: c < input[r].size ∧ c2 < input[r2].size then
              if input[r][c] = Forest.Tree ∧ input[r2][c2] = Forest.Tree then
                result := result + 1
        candidates := candidates ++ [(i, k)]
  result


def solve : IO Unit := do
  let s01 := (squares · input) <$> (0 ... input.size).toList |> List.sum
  let s02 := part02
  IO.println $ s!"Day03: {s01} and {s02}!"

end Day03
