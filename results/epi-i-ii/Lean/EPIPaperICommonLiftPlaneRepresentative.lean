import EPIPaperICommonLiftOrdinaryEquation

/-! A single plane polynomial on the central surface has a homogeneous representative over the thicker base. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
  {b : Ten → R × R} (σ : R →+* K) (τ : K →+* R) (u : σ.comp τ = RingHom.id K)


theorem lift_plane {p : Bin K} (e : p.totalDegree ≤ d) :
    ∃ F : planeGrading R d, Hartogs.value F = MvPolynomial.map τ p := by
  obtain ⟨G,rfl⟩ := homogeneous_lift e
  exact ⟨mapped τ G,mapped_value τ G⟩

include u in
theorem lift_back (p : Bin K) :
    MvPolynomial.map σ (MvPolynomial.map τ p) = p := by
  ext k
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map,← RingHom.comp_apply,u]
  rfl

include u in
theorem global_lift {a : Div} (s : Γ(strict v a,⊤)) :
    ∃ F : planeGrading R a.1.toNat,
      Hartogs.value F = MvPolynomial.map τ (planeEquiv i a s).val ∧
      (forget v a).app ⊤ s = raised (coordinates v) (mapped σ F) := by
  obtain ⟨F,f⟩ := lift_plane τ (mem_sections.mp (planeEquiv i a s).property).1
  refine ⟨F,f,(planeEquiv_eq i a s (mapped σ F)).mp ?_⟩
  rw [mapped_value,f,lift_back σ τ u]

end
end EPI.Incidence.Coble.TwoWeights.Lift
