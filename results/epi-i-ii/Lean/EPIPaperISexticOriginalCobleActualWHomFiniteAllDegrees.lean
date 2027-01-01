import EPIPaperISexticOriginalCobleWActualWholeNativeHomExactDimension

/-! The entire native actual W Hom is finite for every signed degree.
This is a consequence of the genuine named whole Hom dimension theorem,
without any chosen physical polynomial frame or new geometric map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Dg (d t : ℕ) := originalCobleWNativeExtendingHomDegree d t
theorem original_Coble_actual_whole_W_Hom_finite (d t : ℕ) :
    letI : Module K (A K (v K) t ⟶ B K (v K) d) :=
      originalCobleExtensionWHomModule K (v K) d t
    FiniteDimensional K (A K (v K) t ⟶ B K (v K) d) := by
  let _ : Module K (A K (v K) t ⟶ B K (v K) d) :=
    originalCobleExtensionWHomModule K (v K) d t
  by_cases h₀ : 0≤Dg d t
  · exact (original_Coble_W_whole_native_Hom_finrank K d t (Dg d t).toNat
      (Int.toNat_of_nonneg h₀).symm).1
  · apply FiniteDimensional.of_injective
      (0 : (A K (v K) t ⟶ B K (v K) d) →ₗ[K] K)
    intro x y _
    exact (original_Coble_W_whole_native_Hom_negative_eq_zero K d t (lt_of_not_ge h₀) x).trans
      (original_Coble_W_whole_native_Hom_negative_eq_zero K d t (lt_of_not_ge h₀) y).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
