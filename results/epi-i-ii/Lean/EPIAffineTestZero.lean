import EPIActualBlowupTwistDescent
import EPIPullFrameTest
import EPIPaperICriticalActualRelativeReesSecondProjectiveFrame

/-! The pullback of a projective section to any affine test in X₀ vanishes
exactly when its dehomogenization vanishes on that test. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open scoped AlgebraicGeometry
open ProjectiveMarks BlowCenter AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.Incidence.Marked hiding X
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open Bridge EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]
variable {W : Ten → Fin 2 → R}

abbrev affineTest {S : Type u} [CommRing S] (φ : Bin R →+* S) :=
  Spec.map (CommRingCat.ofHom φ) ≫ front R

abbrev value {n : ℕ} (F : planeGrading R n) :=
  TauCeti.dehomogenize (R := R) (0 : Fin 3) F.val

theorem zero_test {S : Type u} [CommRing S] (φ : Bin R →+* S)
    {n : ℕ} (F : planeGrading R n) :
    (affineTest φ).pullbackSections (Twist R (n : ℤ)) ⊤
      (originalAmbientFormsEquiv R n F) = 0 ↔ φ (value F) = 0 := by
  let g := Spec.map (CommRingCat.ofHom φ)
  let M := Twist R (n : ℤ)
  let a := affineTest φ
  have k : ⊤ ≤ a ⁻¹ᵁ XZeroOpen R := top_le_projectiveViaXZero_preimage g
  let b := xZeroFrame R n
  have hb (s : Γ(M,XZeroOpen R)) : ∃ c : Γ(PlaneProj R,XZeroOpen R), c • b = s :=
    (originalSubopenFrameLinearEquiv R n le_rfl).surjective s
  have e : a.pullbackSections M ⊤ (originalAmbientFormsEquiv R n F) =
      a.pullbackSectionsLE M (XZeroOpen R) ⊤ k (xZeroScalar R F • b) := by
    have h := a.pullbackSectionsLE_map M ⊤ ⊤ a.preimage_top.ge
      (homOfLE (le_top : XZeroOpen R ≤ ⊤)) k (originalAmbientFormsEquiv R n F)
    rw [Scheme.Hom.pullbackSectionsLE_top] at h
    exact h.symm.trans (congrArg (a.pullbackSectionsLE M (XZeroOpen R) ⊤ k)
      (restrict_homogeneous_eq_true_frame_smul R F))
  rw [e]
  refine (pull_frame_zero a (chartFrameIso R n).symm b hb ⊤ k (xZeroScalar R F)).trans ?_
  have w : a.appLE (XZeroOpen R) ⊤ k (xZeroScalar R F) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv (φ (value F)) := by
    refine (projectiveViaXZero_scalar_appLE g F).trans ?_
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm (value F)
  rw [w]
  let c := (Scheme.ΓSpecIso (CommRingCat.of S)).inv
  exact (iff_of_eq (congrArg (fun z => c (φ (value F)) = z)
    (map_zero c.hom).symm)).trans
    (ConcreteCategory.bijective_of_isIso c).injective.eq_iff

end
end EPI.Incidence.Coble.Hartogs
