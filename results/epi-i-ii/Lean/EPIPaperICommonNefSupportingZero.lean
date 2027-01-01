import EPIPaperICommonNefParallel

/-! Adding the contact point also treats a supporting hyperplane through zero, with no separate argument for exceptional cycles. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)} {w y : ι → ℝ}


theorem unit_scalar {w y : ι → ℝ} (a : radius w = 1) (b : radius y = 1) :
    ∑ j, w j * y j ≤ 1 := by
  simpa only [a,b,one_mul] using radius_pair w y

theorem supporting_nonnegative (h : sphereOpen U) (a : w ∈ U) {D : ℝ} (hd : 0 ≤ D)
    (e : ∑ j, w j * y j = D)
    (f : ∀ x ∈ U, (∑ j, x j * y j) ≤ D) : y = D • w := by
  have t : y + w = (D+1) • w := by
    apply supporting h a (by linarith)
    · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,e,← sq,← BiranII.radius_sq,(h.1 a).2,one_pow]
    intro x l
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    exact add_le_add (f x l) (unit_scalar (h.1 l).2 (h.1 a).2)
  rw [add_smul,one_smul] at t
  exact add_right_cancel t

end
end EPI.Incidence.Coble.GeometricNef
