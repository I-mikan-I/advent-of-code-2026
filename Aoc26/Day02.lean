import Aoc26.Basic

namespace Day02

def dist : String -> Char -> Option Nat := λ s c => match h: s.toList with
  | [] => .none
  | x :: xs => if x == c then .some 1 else (1 + ·) <$> (dist (String.ofList xs) c)
termination_by s => s.length
decreasing_by
  rename_i _
  unfold String.length; simp; cases xs <;> (rw [h]; grind)

def program := read_input "day02.txt"

def solve01 : IO Nat := do
  let program <- program
  let result : Option Nat := do
    let mut result := 0
    let mut input := "oygbvr"
    for c in program.toList  do
      let .some next := dist (input) c | break
      input := (input.drop next).toString ++ (input.take next).toString
      result := next + result
    result
  return result.getD 0


def solve02 : IO Nat := do
  let mut program <- program
  let mut input := "oygbvr"
  let mut sum := 0
  for _ in 0 ... program.length do
    let next : Option $ Nat × Nat := do
      for i in 0 ... 6 do
        let i := 5 - i
        if let .some dist := dist (program) (input.toList[i]!) then
          return (i + 1, dist)
        else
          continue
      failure
    let .some (i, dist) := next | return sum
    program := (program.take (dist - 1)).toString ++ (program.drop dist).toString
    sum := sum + i
    input := (input.drop i).toString ++ (input.take i).toString
  pure sum

def solve : IO Unit := do
  let s01 <- solve01
  let s02 <- solve02
  IO.println s!"Day02: {s01} and {s02}!"

end Day02
