import EPI.RosterUnits
import EPI.ShiftStrip

/-! All height-zero tests, evaluated at the same lifted coordinates.
The ordering in the original sample and the two-by-five ordering are
related by an explicit permutation. -/
namespace EPI.Roster
open EPI.Sextic EPI.Sextic.Sample Matrix LinearMap Module
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

abbrev Pair := Fin 5 × Fin 2
abbrev unpair : Fin 10 ≃ Pair := (@finProdFinEquiv 5 2).symm

def shiftO (w n : ℕ) : Matrix Pair (Fin n) O :=
  .of fun t j =>
    let a := point (t.1,t.2,false)
    let b := point (t.1,t.2,true)
    (a+1)^(2*j.val) * (invO a)^(2*w) - (b+1)^(2*j.val) * (invO b)^(2*w)

variable {K : Type*} [Field K]

def shifted (x : Contact → K) (w n : ℕ) : Matrix Pair (Fin n) K :=
  .of fun t j =>
    let a := x (t.1,t.2,false)
    let b := x (t.1,t.2,true)
    (a+1)^(2*j.val) / a^(2*w) - (b+1)^(2*j.val) / b^(2*w)

theorem map_shiftO (φ : O →+* K) (w n : ℕ) :
    (shiftO w n).map φ = shifted (φ ∘ point) w n := by
  ext t j
  simp only [shiftO,map_apply,of_apply,shifted,Function.comp_apply,map_sub,map_pow,map_add,
    map_one,map_mul,map_invO φ (point_nonzero _),div_eq_mul_inv,inv_pow]

theorem original_order : ∀ i : Fin 10,
    Sample.pairs i = (reduce (point ((unpair i).1,(unpair i).2,false)),
               reduce (point ((unpair i).1,(unpair i).2,true))) := by
  simp only [reduce_point]
  decide +kernel

theorem reduced_shift (w n : ℕ) :
    shift w n = ((shiftO w n).map reduce).submatrix unpair _root_.id := by
  rw [map_shiftO]
  ext i j
  rw [shift,of_apply,original_order,submatrix_apply,shifted,of_apply]
  rfl

theorem original_shiftedMatrix (w : ℕ) :
    PaperIFiveSextic.shiftedMatrix w =
      ((shiftO w (3*w+1)).map reduce).submatrix Prod.swap _root_.id := by
  rw [map_shiftO]
  ext i j
  simp only [PaperIFiveSextic.shiftedMatrix,submatrix_apply,shifted,of_apply,Function.comp_apply,
    point,model.branch_residue,PaperIFiveSextic.root,Prod.fst_swap,Prod.snd_swap,id_eq,
    div_eq_mul_inv,inv_pow]
  rfl

theorem shifted_rank (φ : O →+* K) (inj : Function.Injective φ) (w n : ℕ) :
    (shift w n).rank ≤ (shifted (φ ∘ point) w n).rank := by
  rw [reduced_shift,← map_shiftO]
  exact (rank_submatrix_le ..).trans (specialized_rank _ _ _ inj)

def shortLift (φ : O →+* K) (d m : ℤ) :=
  shifted (φ ∘ point) (remainder d m).toNat (p d m+1).toNat

theorem short_bound (φ : O →+* K) (inj : Function.Injective φ) (d m : ℤ) :
    finrank K (ker (shortLift φ d m).mulVecLin) ≤ nullity d m := by
  have h := (shortLift φ d m).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at h
  have r : (short d m).rank ≤ (shortLift φ d m).rank := shifted_rank φ inj _ _
  rw [dim_short]
  omega

theorem height_zero_bound (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    finrank K (ker (shortLift (embed K) d m).mulVecLin) ≤ (χ d m).toNat :=
  (short_bound (embed K) (embed_injective K) d m).trans (zero_height a hh).2.2.le

end
end EPI.Roster
