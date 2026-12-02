import Aoc26.Basic

namespace Day01

def solution : String := "Solution01\n"

namespace Except

def ok_or : Except ε α -> (ε -> α) -> α
  | .ok a, _ => a
  | .error e, f => f e

end Except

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

-- def solve : IO (List Nat) := do
--   let input <- read_input "day01.txt"
--   let parsed := parse input
--   return parsed

end Day01
