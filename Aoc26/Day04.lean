import Aoc26.Basic
import Batteries
import Aoc26.Meta
import Std


namespace Day04


def findmin (ca : Array Char) : Nat := Id.run do
  let len := ca.size
  for i in 1 ... len + 1 do
    let slices := ca.toList.toChunks i

    sorry
  sorry


def solve : IO Unit := do
  let input <- read_input "day04.txt"
  let rows := (·.toString.toList.toArray) <$> (input.split "\n").toList

  return ()

end Day04
