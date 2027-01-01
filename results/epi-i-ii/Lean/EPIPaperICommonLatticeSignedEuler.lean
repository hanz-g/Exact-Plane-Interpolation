import EPIPaperICommonLatticeSignedPolynomial

/-! The signed marked class has the predicted Euler characteristic, without effectivity. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

def chi (D : Div) : ℤ := LineBundleClass.eulerCharBelow K (signed i D) 3

theorem chi_effective (p : Nonnegative D) (h : Effective v D) : chi i D = euler D := by
  rw [chi,signed_of_nonneg i p,effective_class i p h]

theorem chi_zero : chi i 0 = 1 := by
  have p : Nonnegative 0 := ⟨le_rfl,fun _ => le_rfl⟩
  have h : Effective v 0 := effective_lower p.1 (by simp [k_formula,norm_formula])
  rw [chi_effective i p h,zero_euler]

theorem chi_add (A B : Div) :
    chi i (A+B) = chi i A + chi i B - 1 + pair A B := by
  let d : Separated (coordsOf v) := separate i
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsIntegral (general v) := integral d
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) := RadialChart.surface_smooth d
  have l := difference K (signed i 0) (signed i A) (signed i B)
  rw [← signed_add,← signed_add,← signed_add,← signed_add,zero_add,zero_add,zero_add,
    signed_intersection] at l
  change chi i (A+B) - chi i A - chi i B + chi i 0 = _ at l
  rw [chi_zero] at l
  omega

theorem chi_nonnegative_class (p : Nonnegative D) : chi i D = euler D := by
  obtain ⟨T,h,u,k,_⟩ := corners v p p
  have e := chi_effective i (h.add p) k
  rw [chi_add,chi_effective i h u,euler_add h p] at e
  omega

theorem chi_signed (D : Div) : chi i D = euler D := by
  have v : D + D⁻ = D⁺ := eq_sub_iff_add_eq.mp (parts D).symm
  have e := chi_nonnegative_class i (positive D)
  rw [← v,chi_add,chi_nonnegative_class i (negative D),signed_euler_add] at e
  omega

end
end EPI.Incidence.Coble.TwoWeights.Lattice
