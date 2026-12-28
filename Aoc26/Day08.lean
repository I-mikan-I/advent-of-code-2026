import Aoc26.Basic
import Aoc26.Meta

/-
Seed: vpfbcgqd
Password start: 1400
Password length: 16
-/

namespace Day08

def seed := "vpfbcgqd"
def ps := 1400
def len := 16

def step_cnt : Nat -> Nat
  | n => (seed.length - 1) + (n * n + n) / 2

def binary_search (l : Nat) (r : Nat) (p : Nat -> Bool) {h : l < r} : Nat :=
  if p l then l else
  if h: l + 1 = r then r else
  let piv := l + (r - l + 1) / 2
  if p piv then binary_search l piv p ( h := by grind)
  else binary_search piv r p (h := by grind)
termination_by r - l
decreasing_by
  · simp; omega
  · omega

def step_inv : Nat -> Nat
  | 0 => 0
  | n@(k + 1) =>
    let result := binary_search 0 n (λ k => step_cnt k >= n) (h := by grind)
    result

partial def letter_pos_inv : Nat -> Char
  | n =>
    if h: n < seed.length then seed.toList[n] else
    let last_step := (step_inv n)
    let begin_last_step := (step_cnt (last_step - 1))
    let offset := n - begin_last_step
    let copied_from := (last_step - 1) + last_step - offset
    letter_pos_inv copied_from


def part01 : String :=
  String.ofList ((ps - 1 ... ps + len - 1).toList.map letter_pos_inv)

def part02 : String :=
  String.ofList (( 100000000000000 +  ps - 1 ...  100000000000000 + ps + len - 1).toList.map letter_pos_inv)

def solve : IO Unit :=
  IO.println s!"Day08: {part01} and {part02}!"

end Day08
