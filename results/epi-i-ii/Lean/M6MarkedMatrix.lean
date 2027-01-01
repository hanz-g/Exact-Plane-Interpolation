import M6WordsSeed
import M6OrderedHassePair
import M6KernelSemantic
namespace PaperOneDirectM6
open PaperI.M6F17 PaperOneIntegerMinor BiranII PaperOnePacked
private theorem bounds {m : Nat} {v : Nat × Nat} (h : v ∈ pairs m) : v.1 + v.2 < m := by
  obtain ⟨s,hs,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have h1 := List.mem_range.mp hs
  have h2 := List.mem_range.mp ha
  omega
private theorem countPairs (m : ℕ) : (pairs m).length = ((List.range m).map (fun s => s+1)).sum := by
  simp only [pairs,List.length_flatMap,List.length_map,List.length_range]
private theorem len20 : (pairs 20).length = 210 := by rw [countPairs]; decide
private theorem len6 : (pairs 6).length = 21 := by decide
def cPair (i : Fin 210) : Nat × Nat := (pairs 20)[i.val]'(by rw [len20]; exact i.isLt)
def jPair (i : Fin 210) : Nat × Nat := (pairs 6)[i.val%21]'(by rw [len6]; omega)
private theorem cBound (i : Fin 210) : (cPair i).1+(cPair i).2 < 20 :=
  bounds (m := 20) (List.getElem_mem (show i.val < (pairs 20).length by rw [len20]; exact i.isLt))
private theorem jBound (i : Fin 210) : (jPair i).1+(jPair i).2 < 6 :=
  bounds (m := 6) (List.getElem_mem (show i.val%21 < (pairs 6).length by rw [len6]; omega))
def cSel (i : Fin 210) : Cols 20 := PaperOneOrderedPair.pairCol (cPair i) (cBound i)
def rSel (i : Fin 210) : Rows (fun _ : Fin 10 => 6) :=
  ⟨⟨i.val/21,by have := i.isLt; omega⟩,PaperOneOrderedPair.pairCol (jPair i) (jBound i)⟩
def z (i : Fin 10) : ℤ × ℤ := (i.val,Ys.getD i.val 0)
noncomputable def realA : Matrix (Fin 210) (Fin 210) (ZMod 17) :=
  (((integral z (fun _ : Fin 10 => 6) 20).submatrix rSel cSel).map (Int.castRingHom (ZMod 17)))

/-- Forward proof only: the actual Hasse row at precisely the two selectors;
no summing over a differently ordered abstract model. -/
theorem actualEntry (i j : Fin 210) :
    (realA i j).val =
      (smallCoeff (i.val/21) (cPair j).1 (jPair i).1 *
       smallCoeff (Ys.getD (i.val/21) 0) (cPair j).2 (jPair i).2)%17 := by
  have hc := cBound j
  have hr := jBound i
  rw [smallCoeff_correct _ _ _ (by omega) (by omega),
      smallCoeff_correct _ _ _ (by omega) (by omega)]
  simp only [realA,Matrix.map_apply,Matrix.submatrix_apply,cSel,rSel,
    PaperOneOrderedPair.integerEntry,Int.coe_castRingHom,idigit,z,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
    ZMod.val_natCast, Nat.mul_mod_mod, Nat.mod_mul_mod]
end PaperOneDirectM6


namespace PaperOneDirectM6
open PaperI.M6F17 PaperOnePacked BiranII

private theorem encode_ofFn {n : ℕ} (b : ℕ) (f : Fin n → ℕ) :
    (List.ofFn f).foldr (fun x s => x+b*s) 0 = encode b f := by
  induction n with
  | zero => simp [encode]
  | succ n ih => simp only [List.ofFn_succ,List.foldr_cons,encode,ih]

private theorem enumerates : List.ofFn cPair = pairs 20 := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using len20.symm
  · intro i h₁ h₂
    simp only [List.getElem_ofFn,cPair]

private theorem secondIndex (i : Fin 210) : (pairs 6).getD (i.val % 21) (0,0) = jPair i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem]
  · rfl

theorem actualRowEncoding (i : Fin 210) : actualPackedRow i.val =
    encode 65536 (fun j : Fin 210 => (realA i j).val) := by
  let F : ℕ × ℕ → ℕ := fun c =>
    (smallCoeff (i.val/21) c.1 (jPair i).1 *
     smallCoeff (Ys.getD (i.val/21) 0) c.2 (jPair i).2)%17
  let f : Fin 210 → ℕ := fun j => (realA i j).val
  have eqf : F ∘ cPair = f := funext (fun j => (actualEntry i j).symm)
  have order : (pairs 20).map F = List.ofFn f :=
    (congrArg (List.map F) enumerates.symm).trans
      ((List.map_ofFn (f := cPair) (g := F)).trans (congrArg List.ofFn eqf))
  have first : actualPackedRow i.val = ((pairs 20).map F).foldr (fun x s => x+65536*s) 0 := by
    unfold actualPackedRow
    rw [secondIndex]
  exact first.trans ((congrArg (fun l : List ℕ => l.foldr (fun x s => x+65536*s) 0) order).trans
    (encode_ofFn 65536 f))
end PaperOneDirectM6
