import Std.Internal.Parsec

def read_input : (filename : String) -> IO String := fun filename =>
  IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ filename


def gauss  (n m : Nat) (coeffs : Vector (Vector Int n) n) (vals : Vector (Vector Int m) n) : Vector (Vector Int m) n :=
  let find_pivot (coeffs : Vector (Vector Int n) n) (col : Fin n) : (Fin n × Int) :=
    ((λ (k) => let k2 : (Fin n) := sorry; (k2, -(coeffs[k2][col]))) <$> ((0 ... n).toList.attach.find?
      (λ (k) =>
        let k2 : Fin n := Fin.mk (k.val) (by unfold Std.Rco.toList; grind?)
        coeffs[k2][col] != 0))).getD (Fin.mk 0 (by sorry), 0)

  sorry
