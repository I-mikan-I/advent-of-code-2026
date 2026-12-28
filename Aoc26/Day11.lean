import Aoc26.Basic
import Aoc26.Meta

namespace Day11

def f := load_input "day11.txt" day11
def part01 := ((load_input "day11.txt" day11) 2026)

def InIvs (ivs : List (Int × Int)) (x : Int) : Prop :=
  ∃ p ∈ ivs, p.1 ≤ x ∧ x ≤ p.2

private theorem inIvs_cons (p : Int × Int) (ps : List (Int × Int)) (x : Int) :
    InIvs (p :: ps) x ↔ (p.1 ≤ x ∧ x ≤ p.2) ∨ InIvs ps x := by
  simp [InIvs]

def mergeSortedAux (out : List (Int × Int)) (cur : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => (cur :: out).reverse
  | q :: rest =>
    if q.1 ≤ cur.2 + 1 && cur.1 ≤ q.2 + 1 then
      mergeSortedAux out (min cur.1 q.1, max cur.2 q.2) rest
    else
      mergeSortedAux (cur :: out) q rest

def mergeIvs (ivs : List (Int × Int)) : List (Int × Int) :=
  match (ivs.filter fun (a, b) => a ≤ b).mergeSort fun a b => a.1 ≤ b.1 with
  | [] => []
  | p :: rest => mergeSortedAux [] p rest

private theorem inIvs_mergeSortedAux (out : List (Int × Int)) (cur : Int × Int)
    (rest : List (Int × Int)) (x : Int) :
    InIvs (mergeSortedAux out cur rest) x ↔
      InIvs out x ∨ (cur.1 ≤ x ∧ x ≤ cur.2) ∨ InIvs rest x := by
  induction rest generalizing out cur with
  | nil => simp [mergeSortedAux, InIvs, or_comm]
  | cons q qs ih =>
    unfold mergeSortedAux
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ih, inIvs_cons]
      grind
    · rw [ih, inIvs_cons, inIvs_cons]
      grind

private theorem inIvs_mergeIvs (ivs : List (Int × Int)) (x : Int) :
    InIvs (mergeIvs ivs) x ↔ InIvs ivs x := by
  unfold mergeIvs
  have hmem : ∀ p, p ∈ ((ivs.filter fun (a, b) => a ≤ b).mergeSort fun a b => a.1 ≤ b.1) ↔
      p ∈ ivs ∧ p.1 ≤ p.2 := by
    intro p
    simp [List.mem_mergeSort]
  split
  · rename_i hnil
    simp only [InIvs, List.not_mem_nil, false_and, exists_false, false_iff, not_exists, not_and]
    intro p hp h1 h2
    have : p ∈ ([] : List (Int × Int)) := hnil ▸ (hmem p).mpr ⟨hp, by omega⟩
    contradiction
  · rename_i p rest hcons
    rw [inIvs_mergeSortedAux]
    have hnil : ¬InIvs [] x := by simp [InIvs]
    simp only [hnil, false_or, ← inIvs_cons, ← hcons]
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      exact ⟨q, ((hmem q).mp hq).1, h1, h2⟩
    · rintro ⟨q, hq, h1, h2⟩
      exact ⟨q, (hmem q).mpr ⟨hq, by omega⟩, h1, h2⟩

def invAdd (c : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  mergeIvs <| ivs.map fun (lo, hi) => (lo - c, hi - c)

def invSub (c : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  mergeIvs <| ivs.map fun (lo, hi) => (c - hi, c - lo)

def invAddGt (c k : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  mergeIvs <| ivs.flatMap fun (lo, hi) => [(max (lo - c) (k + 1), hi - c), (lo, min hi k)]

def invAddLt (c k : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  mergeIvs <| ivs.flatMap fun (lo, hi) => [(lo - c, min (hi - c) (k - 1)), (max lo k, hi)]

def invSubGt (c k : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  mergeIvs <| ivs.flatMap fun (lo, hi) => [(max (c - hi) (k + 1), c - lo), (lo, min hi k)]

def invSubLt (c k : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  mergeIvs <| ivs.flatMap fun (lo, hi) => [(c - hi, min (c - lo) (k - 1)), (max lo k, hi)]

private theorem inIvs_add_true (c : Int) (ivs : List (Int × Int)) (x : Int) :
    InIvs ivs ((fun a => if True then a + c else a) x) ↔ InIvs (invAdd c ivs) x := by
  rw [invAdd, inIvs_mergeIvs]
  simp only [InIvs, List.mem_map, ite_true]
  exact ⟨fun ⟨⟨lo, hi⟩, hp, h1, h2⟩ => ⟨_, ⟨(lo, hi), hp, rfl⟩, by omega⟩,
         fun ⟨_, ⟨⟨lo, hi⟩, hp, rfl⟩, h1, h2⟩ => ⟨(lo, hi), hp, by omega⟩⟩

private theorem inIvs_sub_true (c : Int) (ivs : List (Int × Int)) (x : Int) :
    InIvs ivs ((fun a => if True then c - a else a) x) ↔ InIvs (invSub c ivs) x := by
  rw [invSub, inIvs_mergeIvs]
  simp only [InIvs, List.mem_map, ite_true]
  exact ⟨fun ⟨⟨lo, hi⟩, hp, h1, h2⟩ => ⟨_, ⟨(lo, hi), hp, rfl⟩, by omega⟩,
         fun ⟨_, ⟨⟨lo, hi⟩, hp, rfl⟩, h1, h2⟩ => ⟨(lo, hi), hp, by omega⟩⟩

private theorem inIvs_add_gt (c k : Int) (ivs : List (Int × Int)) (x : Int) :
    InIvs ivs ((fun a => if a > k then a + c else a) x) ↔ InIvs (invAddGt c k ivs) x := by
  rw [invAddGt, inIvs_mergeIvs]
  simp only [InIvs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨lo, hi⟩, hp, h⟩; split at h
    · exact ⟨_, ⟨(lo, hi), hp, Or.inl rfl⟩, by omega⟩
    · exact ⟨_, ⟨(lo, hi), hp, Or.inr rfl⟩, by omega⟩
  · rintro ⟨_, ⟨⟨lo, hi⟩, hp, rfl | rfl⟩, h1, h2⟩ <;> (refine ⟨(lo, hi), hp, ?_⟩; split <;> omega)

private theorem inIvs_add_lt (c k : Int) (ivs : List (Int × Int)) (x : Int) :
    InIvs ivs ((fun a => if a < k then a + c else a) x) ↔ InIvs (invAddLt c k ivs) x := by
  rw [invAddLt, inIvs_mergeIvs]
  simp only [InIvs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨lo, hi⟩, hp, h⟩; split at h
    · exact ⟨_, ⟨(lo, hi), hp, Or.inl rfl⟩, by omega⟩
    · exact ⟨_, ⟨(lo, hi), hp, Or.inr rfl⟩, by omega⟩
  · rintro ⟨_, ⟨⟨lo, hi⟩, hp, rfl | rfl⟩, h1, h2⟩ <;> (refine ⟨(lo, hi), hp, ?_⟩; split <;> omega)

private theorem inIvs_sub_gt (c k : Int) (ivs : List (Int × Int)) (x : Int) :
    InIvs ivs ((fun a => if a > k then c - a else a) x) ↔ InIvs (invSubGt c k ivs) x := by
  rw [invSubGt, inIvs_mergeIvs]
  simp only [InIvs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨lo, hi⟩, hp, h⟩; split at h
    · exact ⟨_, ⟨(lo, hi), hp, Or.inl rfl⟩, by omega⟩
    · exact ⟨_, ⟨(lo, hi), hp, Or.inr rfl⟩, by omega⟩
  · rintro ⟨_, ⟨⟨lo, hi⟩, hp, rfl | rfl⟩, h1, h2⟩ <;> (refine ⟨(lo, hi), hp, ?_⟩; split <;> omega)

private theorem inIvs_sub_lt (c k : Int) (ivs : List (Int × Int)) (x : Int) :
    InIvs ivs ((fun a => if a < k then c - a else a) x) ↔ InIvs (invSubLt c k ivs) x := by
  rw [invSubLt, inIvs_mergeIvs]
  simp only [InIvs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨lo, hi⟩, hp, h⟩; split at h
    · exact ⟨_, ⟨(lo, hi), hp, Or.inl rfl⟩, by omega⟩
    · exact ⟨_, ⟨(lo, hi), hp, Or.inr rfl⟩, by omega⟩
  · rintro ⟨_, ⟨⟨lo, hi⟩, hp, rfl | rfl⟩, h1, h2⟩ <;> (refine ⟨(lo, hi), hp, ?_⟩; split <;> omega)

set_option maxRecDepth 2000 in
def preimage : { ivs : List (Int × Int) // ∀ x, f x = 2026 ↔ InIvs ivs x } := by
  refine ⟨?_, fun x => ?_⟩
  rotate_left
  have h : f x = 2026 ↔ InIvs [(2026, 2026)] (f x) := by simp [InIvs]; omega
  rw [h]
  unfold f
  repeat (
    first
    | rw [inIvs_add_true]
    | rw [inIvs_sub_true]
    | rw [inIvs_add_gt]
    | rw [inIvs_add_lt]
    | rw [inIvs_sub_gt]
    | rw [inIvs_sub_lt])
def countIvs (ivs : List (Int × Int)) : Nat :=
  ivs.foldl (fun s (lo, hi) => s + (hi - lo + 1).toNat) 0

def part02 : Nat := countIvs preimage.val

def solve : IO Unit := do
  IO.println s!"Day11: {part01} and {part02}!"

end Day11
