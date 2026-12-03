import Aoc26.Basic
import Aoc26.Meta
import Std


def solution : String := "Solution01\n"

namespace Except

def ok_or : Except ε α -> (ε -> α) -> α
  | .ok a, _ => a
  | .error e, f => f e

end Except

namespace Day01
def input := load_input "day01.txt" day01

-- open Std.Internal.Parsec.String
-- def parse : String -> List Nat
--   | s => let p : Parser $ List Nat := do
--       let mut result : List Nat := []
--       for _ in 0 ... 100000 do
--         ws.attempt
--         let next? <- (Functor.map some digits.attempt).orElse (λ _ => pure none)
--         if let .some x := next? then
--           result := result ++ [x]
--         else break
--       pure result
--     let parsed := (p.run s).ok_or (λ _ => [0])
--     parsed


def _solve : IO (List Nat) := do
  let counts : Std.HashMap Nat Nat :=
    input.foldl (λ dict val => ((dict.insert val ∘ (1 + ·)) <$> ((dict.get? val <|> .some 0))).getD dict ) {}
  let sorted := counts.toList.mergeSort (λ (_, x) (_, y) => x <= y) |> List.reverse |> List.map (·.fst)
  return sorted

def solve01 : IO Nat := do
  let res <- _solve
  return res[0]! * res[1]! * res[2]!

def solve02 : IO Nat := do
  let res <- _solve
  let res := res.reverse
  return res[0]! * res[1]! * res[2]!

def solve : IO Unit := do
  let s01 <- solve01
  let s02 <- solve02
  IO.println s!"Day01: {s01} and {s02}!"
end Day01
