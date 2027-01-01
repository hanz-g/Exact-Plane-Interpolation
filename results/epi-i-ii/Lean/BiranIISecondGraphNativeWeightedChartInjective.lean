import BiranIISecondGraphNativeWeightedAwayEqualizer

/-! The original homogeneous coefficient in a graph ideal power is
faithfully read by one actual native regular pivot chart. -/
namespace BiranII.SecondGraphNativeWeightedChartInjective
open Polynomial HomogeneousLocalization
open BiranII.SecondGraphNativeWeightedAwayEqualizer BiranII.SecondGraphNativeHomogeneousPivot
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem native_weighted_away_coefficient_injective (J : Ideal R)
    {a : R} (ha : a ∈ J) (ha0 : a ∈ R⁰) (n : ℕ) :
    Function.Injective (nativeWeightedAwayCoefficient J ha n) := by
  intro s t H
  let f : reesAlgebra J := reesAlgebra.monomialDegreeOne ha
  let d : Submonoid.powers f := ⟨f^n, ⟨n, rfl⟩⟩
  let x : reesAlgebra J := ⟨monomial n s.val, reesAlgebra.monomial_mem.mpr s.property⟩
  let y : reesAlgebra J := ⟨monomial n t.val, reesAlgebra.monomial_mem.mpr t.property⟩
  have H' := congrArg (fun z : Away (reesAlgebra.grade J) f => z.val) H
  have H'' : Localization.mk x d = Localization.mk y d := H'
  have hf : f ∈ (reesAlgebra J)⁰ := original_native_graph_homogeneous_pivot_regular J ha ha0
  have hd : Submonoid.powers f ≤ nonZeroDivisors (reesAlgebra J) := Submonoid.powers_le.mpr hf
  have Hnum : x * f ^ n = f ^ n * y :=
    (Localization.r_iff_of_le_nonZeroDivisors hd x y d d).mp (Localization.mk_eq_mk_iff.mp H'')
  have Hsub : f ^ n * (x - y) = 0 := by
    rw [mul_sub, mul_comm (f ^ n) x, Hnum, sub_self]
  have Heq : x = y := sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp (pow_mem hf n) _ Hsub)
  apply Subtype.ext
  have hCoeff := congrArg (fun w : reesAlgebra J => (w : R[X]).coeff n) Heq
  simpa only [x, y, Polynomial.coeff_monomial_same] using hCoeff

end
end BiranII.SecondGraphNativeWeightedChartInjective
