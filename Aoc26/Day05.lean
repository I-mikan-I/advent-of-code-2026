import Aoc26.Basic
import Aoc26.Meta


namespace Day05

def input := load_input "day05.txt" day05
#eval input

namespace Button

def apply : Button -> (Nat) ->  Nat
  | .append k, n => n * 10 + k
  | .mul k, n => n * k
  | .div k, n => n / k
  | .subst f t, n => Nat.toDigits 10 n |> List.map (λ c => if c = f then t else c) |> (Nat.ofDigitChars 10 · 0)
  | .backspace, n => n / 10
  | .octal, n => Nat.toDigits 8 n |> (Nat.ofDigitChars 10 · 0)

end Button

def expand : Std.HashSet Nat -> Std.HashSet Nat := λ s =>
  let next := s.iter.flatMap (λ val =>
    (input.map (λ b => b.apply val)).iter
  ) |> Std.Iter.toHashSet
  s.union next

def part02 : Nat := Id.run do
  let mut current : Std.HashSet Nat := {0}
  for _ in 0 ... 10000 do
    let next := expand current |> Std.HashSet.filter (· < 10000)
    if current.size == next.size then break else current := next
  let sum := current.fold (· + ·) 0
  return sum

def solve : IO Unit := do
  let result := {0} |> expand |> expand |> expand
  let sum := result.fold (· + ·) 0
  IO.println s!"Day05: {sum} and {part02}"

end Day05
