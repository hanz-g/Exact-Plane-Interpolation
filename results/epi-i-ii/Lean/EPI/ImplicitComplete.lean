import EPI.NormalArcSeries

/-! The X-adic completeness and separation needed for lifting a rectangular system of equations. The limit is defined coefficient by coefficient. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
open PowerSeries
variable {n m : ℕ} {x y x' y' : PowerSeries K}

theorem series_complete (K : Type*) [Field K] : Complete (X : PowerSeries K) := by
  constructor
  · intro z h
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    exact X_pow_dvd_iff.mp (h (n+1)) _ (lt_add_one _)
  intro u a
  have b (m n : ℕ) (r : m ≤ n) : X^m ∣ u n - u m := by
    induction n, r using Nat.le_induction with
    | base => simp
    | succ n h k =>
      rw [← sub_add_sub_cancel (u (n+1)) (u n) (u m)]
      exact dvd_add (dvd_trans (pow_dvd_pow _ h) (a n)) k
  refine ⟨PowerSeries.mk (fun i => coeff i (u (i+1))),fun n => X_pow_dvd_iff.mpr ?_⟩
  intro i h
  have z := X_pow_dvd_iff.mp (b (i+1) n h) i (lt_add_one _)
  rw [map_sub,sub_eq_zero] at z
  rw [map_sub,coeff_mk,z,sub_self]

theorem residue (K : Type*) [Field K] :
    Modulus (X : PowerSeries K) constantCoeff := fun _ => X_dvd_iff.symm

theorem vanish_next (b : X^n ∣ x) (h : coeff n x = 0) : X^(n+1) ∣ x := by
  apply X_pow_dvd_iff.mpr
  intro m l
  rcases (show m ≤ n by omega).eq_or_lt with r|r
  · rwa [r]
  exact X_pow_dvd_iff.mp b _ r

theorem first_coeff (y : PowerSeries K) (n : ℕ) :
    coeff n (X^n*y) = constantCoeff y := by
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff]

end
end EPI.Incidence.Implicit
