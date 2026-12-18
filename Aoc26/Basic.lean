import Std.Internal.Parsec

def read_input : (filename : String) -> IO String := fun filename =>
  IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ filename


def gauss  {n m : Nat} (coeffs : Vector (Vector Rat n) n) (vals : Vector (Vector Rat m) n) : Vector (Vector Rat n) n × Vector (Vector Rat m) n :=
  let find_pivot (coeffs : Vector (Vector Rat n) n) (col curr_row : Fin n) : (Fin n × Rat) :=
    ((λ (k) => let k2 : (Fin n) := Fin.mk (k.val) ((by have := k.property; rw [Std.Rco.mem_toList_iff_mem] at this; have := Std.Rco.lt_upper_of_mem this; grind )); (k2, (coeffs[k2][col]))) <$> ((curr_row.val ... n).toList.attach.find?
      (λ (k) =>
        let k2 : Fin n := Fin.mk (k.val) (by have := k.property; rw [Std.Rco.mem_toList_iff_mem] at this; have := Std.Rco.lt_upper_of_mem this; grind )
        coeffs[k2][col] != 0))).getD (Fin.mk 0 (by have := col.isLt; omega), 0)
  let normalize {k : Nat} (row: Vector Rat k) (coeff : Rat) : Vector Rat k :=
    row.map (· / coeff)
  let subtract {k : Nat} (row : Vector Rat k) (f: Vector Rat k) (coeff: Rat) : Vector Rat k :=
    (f.zip row) |> (λ vec => vec.map (λ (val, fval) => val - coeff * fval))
  Id.run do
    let mut coeffs := coeffs
    let mut vals := vals
    let mut _curr_row := 0
    for h: col in List.finRange n do
      let curr_row : Fin n := ⟨ min _curr_row col, by grind ⟩
      let (row, coeff) := find_pivot coeffs col curr_row
      if coeff = 0 then continue else _curr_row :=  _curr_row + 1
      coeffs := coeffs.set row (normalize (coeffs[row]) coeff)
      vals := vals.set row (normalize (vals[row]) coeff)
      /- swap -/
      coeffs := coeffs.swap curr_row row
      vals := vals.swap curr_row row
      /- subtract -/
      for h: row2 in (0 ... n) do
        if row2 = curr_row then continue
        let subcoeff := coeffs[row2][col]
        if subcoeff = 0 then continue
        coeffs := coeffs.set row2 (subtract (coeffs[curr_row]) (coeffs[row2]) subcoeff)
        vals := vals.set row2 (subtract (vals[curr_row]) (vals[row2]) subcoeff)
    return (coeffs, vals)


partial def fix [Inhabited β] (f : (α -> β) -> α -> β) : α -> β := f (fix f)
