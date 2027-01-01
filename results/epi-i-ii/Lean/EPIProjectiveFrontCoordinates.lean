import EPIProjectivePuncturePolynomial
import EPI.SeamMarkedPlaneCover

/-! Apply projective extension on the exact complement of the moving centre. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open scoped AlgebraicGeometry
open ProjectiveMarks
open EPI.Incidence.Marked hiding X
open Bridge EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]

theorem front_identification (R : Type u) [CommRing R] :
    front R = xZeroParameterization R := rfl

theorem front_range (R : Type u) [CommRing R] :
    (front R).opensRange = XZeroOpen R := ProjCoordinates.inclusion_range R (0 : Fin 3)

theorem front_coeff (f : Bin R) :
    (front R).appLE (XZeroOpen R) ⊤ (top_le_xZeroParameterization_preimage R)
        (planeRing R f) =
      (Scheme.ΓSpecIso (CommRingCat.of (Bin R))).inv f := by
  let p : BoundedPlane R f.totalDegree :=
    ⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  obtain ⟨F,e⟩ := (homogeneousChartEquiv R f.totalDegree).surjective p
  have z : TauCeti.dehomogenize (R := R) (0 : Fin 3) F.val = f :=
    congrArg Subtype.val e
  have h := xZeroParameterization_appLE_true_frame_coefficient R F
  rw [← plane_scalar,z] at h
  exact h

theorem front_basic (f : Bin R) :
    front R ⁻¹ᵁ (PlaneProj R).basicOpen (planeRing R f) = PrimeSpectrum.basicOpen f := by
  have h := Scheme.basicOpen_appLE (front R) ⊤ (XZeroOpen R)
    (top_le_xZeroParameterization_preimage R) (planeRing R f)
  rw [front_coeff,inf_of_le_right le_top,basicOpen_eq_of_affine] at h
  exact h.symm

theorem cover {W : Ten → Fin 2 → R} (d : Separated W) :
    XZeroOpen R ⊔ outside W = ⊤ := by
  apply top_unique
  intro z _
  by_cases h : z ∈ (centre W).support
  · left
    rw [← front_range]
    change z ∈ (↑(centre W).support : Set (Plane R)) at h
    rw [ProjectiveMarks.support d,Set.mem_iUnion] at h
    obtain ⟨j,x,rfl⟩ := h
    exact ⟨atMark (W j) x,rfl⟩
  · exact Or.inr h


variable {W : Ten → Fin 2 → R}

theorem avoids (d : Separated W) (f : Bin R) (h : ∀ j, MvPolynomial.eval (W j) f = 0) :
    (PlaneProj R).basicOpen (planeRing R f) ≤ outside W := by
  intro z hz
  change z ∉ (↑(centre W).support : Set (Plane R))
  rw [ProjectiveMarks.support d,Set.mem_iUnion]
  rintro ⟨j,x,rfl⟩
  change atMark (W j) x ∈ front R ⁻¹ᵁ (PlaneProj R).basicOpen (planeRing R f) at hz
  rw [front_basic] at hz
  change MvPolynomial.eval (W j) f ∉ x.asIdeal at hz
  exact hz ((h j).symm ▸ Ideal.zero_mem _)

theorem puncture (d : Separated W) (i : Fin 2) :
    away i (fun j => W j i) Finset.univ ≤ outside W := by
  apply avoids d
  intro j
  rw [strip,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_self]

theorem plane {n : ℕ} (d : Separated W)
    (s : Γ(Twist R (n : ℤ),outside W)) :
    ∃! F : Bin R, F.totalDegree ≤ n ∧
      restr (show XZeroOpen R ⊓ outside W ≤ XZeroOpen R from inf_le_left)
        (planeRing R F) = coefficient s :=
  read (puncture d 0) (puncture d 1) (cover d) s

end
end EPI.Incidence.Coble.Hartogs
