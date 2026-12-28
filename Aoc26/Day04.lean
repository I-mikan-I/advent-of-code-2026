import Aoc26.Basic
import Batteries
import Aoc26.Meta
import Std


namespace Day04


def findmin (ca : Array Char) : Nat := Id.run do
  let len := ca.size
  for i in 1 ... len + 1 do
    let slices := ca.toList.toChunks i
    let choices := slices.foldl
      (λ choices chunk => (chunk ++ (List.replicate (i - chunk.length) '?')).zip choices |> List.map (
        λ (elem, choice) =>  match choice with
          | .ok '?' => .ok elem
          | .ok c => if c = elem ∨ elem = '?' then .ok c else .error ()
          | _ => .error ()
      ))
      $ List.replicate i (Except.ok '?')
    if choices.all (·.isOk) then return i
  dbg_trace "findmin unreachable!"
  return 99999


def solve : IO Unit := do
  let input <- read_input "day04.txt"
  let rows := (·.toString.toList.toArray) <$> (input.split "\n").toList
  let result1 := findmin <$> rows |> List.sum
  let rows2 := (·.toString.toList.toArray) <$> (input.split "\n").toList
  let rows2 := rows2.foldl Array.append {}
  let result2 := rows2 |> findmin
  IO.println s!"Day04: {result1} and {result2}!"
  return ()

end Day04
