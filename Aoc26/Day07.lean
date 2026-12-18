import Aoc26.Meta
import Aoc26.Basic

namespace Day07
def input2 := load_input "day07.txt" day07
def exprs := input2.1
def mapping := input2.2
def input: Std.HashMap Id (List Expr) := exprs.foldl (λ s (k, v) => s.insert k ((s.getD k []).append [v])) {}

def solveEqs :=  Id.run do
  let maxId := mapping.size
  let system := input.toList.flatMap (λ (id, exprs) =>
    exprs.map (λ e => match e with
      | Expr.const x y =>
        let coeff := (Array.replicate id (Rat.ofInt 0)) ++ #[1] ++ (Array.replicate (maxId - id) 0)
        let vals := #v[Rat.ofInt x, y]
        (coeff, vals)
      | Expr.between l r =>
        /- id = l/2 + r2 -/
        let coeff := (Array.replicate (maxId + 1) 0)
        let coeff := coeff.set! id (-1)
        let coeff := coeff.set! l (0.5)
        let coeff := coeff.set! r (0.5)
        (coeff, #v[0, 0])
      | Expr.offset of x y =>
        let coeff := (Array.replicate (maxId + 1) 0)
        let coeff := coeff.set! id (-1)
        let coeff := coeff.set! of (1)
        (coeff, #v[-x, -y])
    )
  )
  let system : {x :  Array (Vector Rat (maxId + 1)) × Array (Vector Rat 2) // x.fst.size == x.snd.size} := system.foldl (λ ⟨ (coeffs, vals), h ⟩ (coeff, val) =>
    ⟨(coeffs.push (Vector.ofFn (λ i => coeff.getD i 0)), vals.push val), by grind ⟩
   ) ⟨ (#[], #[]), by grind ⟩
  let system := (Vector.ofFn (λ i => system.val.1.getD i 0), Vector.ofFn (λ i => system.val.2.getD i 0))
  gauss system.1 system.2

def part02 : String := Id.run do
  let solution := solveEqs
  let xId := mapping["X"]!
  let xIdx := (solution.1.zip (Vector.ofFn (id))).find? (λ (row, _) => row[xId]! = 1) |> (Option.get!) |> (·.2)
  let point := solution.2[xIdx]!.toList
  return s!"{point[0]!},{point[1]!}"

def part01 : String := Id.run do
  let solution := solveEqs
  let xId := mapping["SHOVEL"]!
  let xIdx := (solution.1.zip (Vector.ofFn (id))).find? (λ (row, _) => row[xId]! = 1) |> (Option.get!) |> (·.2)
  let point := solution.2[xIdx]!.toList
  return s!"{point[0]!},{point[1]!}"


def solve :IO Unit := do
  IO.println s!"Day07: {part01} and {part02}!"


end Day07
