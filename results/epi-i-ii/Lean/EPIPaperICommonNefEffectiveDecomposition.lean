import EPIPaperICommonNefEffectiveVector

/-! The class of an arbitrary effective Cartier divisor is a sum of the marked vectors of its prime components. -/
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

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor


variable {B : (general v).IdealSheafData}


theorem effective_weil (c : B.IsEffectiveCartier) :
    ∃ D : SchemeWeilDivisor (general v), 0 ≤ D ∧
      (weilClass i D).toMul = divisor c ∧ (D = 0 → B = ⊤) := by
  have : AlgebraicGeometry.IsNoetherian (general v) := noetherian_ten v
  have : IsIntegral (general v) := integral (separate i)
  have : ∀ x : general v, UniqueFactorizationMonoid ((general v).presheaf.stalk x) :=
    factorial_ten i
  have := TauCeti.AlgebraicGeometry.IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X:=general v)
  let T := ofEffectiveCartier c
  refine ⟨T.toWeilDivisor,(isEffective_iff_toWeilDivisor_nonneg _).mp
    (isEffective_ofEffectiveCartier c),?_,?_⟩
  · change (weilToLineBundleClassHom (general v) T.toWeilDivisor).toMul = _
    rw [weilToLineBundleClassHom_toWeilDivisor]
    exact toLineBundleClass_ofEffectiveCartier c
  intro z
  have t := toWeilDivisor_eq_zero_iff.mp z
  exact (ofEffectiveCartier_eq_iff c (isEffectiveCartier_top _)).mp
    (t.trans ofEffectiveCartier_top.symm)

theorem divisor_coordinates [Infinite K] (c : B.IsEffectiveCartier) :
    ∃ A, Effective v A ∧ divisor c = signed i A := by
  obtain ⟨D,p,e,_⟩ := effective_weil i c
  exact ⟨vectorSum i D,effective_vector i D p,e.symm.trans (vector_eq_signed i D).symm⟩

end
end EPI.Incidence.Coble.GeometricNef
