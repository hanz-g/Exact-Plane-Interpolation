import EPISectionsOffCentre
import EPIProjectiveFrontCoordinates
import EPICartierOpenDetection

/-! All global sections of the pulled-back twist on the marked blowup come uniquely from the plane. -/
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
open Bridge EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]
variable {W : Ten → Fin 2 → R}

theorem twist_frames (R : Type u) [CommRing R] (n : ℤ) : HasNativeCofinalFrames (Twist R n) := by
  have xs (i : Fin 3) : MvPolynomial.X i ∈ planeGrading R 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule i
  exact proj_hasNativeCofinalFrames MvPolynomial.X xs
    (Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) R).le) n

theorem pulled_frames (W : Ten → Fin 2 → R) (n : ℤ) :
    HasNativeCofinalFrames ((pullback (down W)).obj (Twist R n)) :=
  pullback_hasNativeCofinalFrames _ _ (twist_frames R n)

theorem detected (W : Ten → Fin 2 → R) (n : ℤ) :
    Function.Injective (cut ((pullback (down W)).obj (Twist R n))
      (show down W ⁻¹ᵁ outside W ≤ ⊤ from le_top)) := by
  apply punctured (pulled_frames W n) (exceptional_cartier W)
  change (⊤ : (Surface W).Opens) ⊓ ((centre W).comap (down W)).support.compl ≤ _
  rw [Scheme.IdealSheafData.support_comap]
  exact inf_le_right

theorem pull_bijective (d : Separated W) (n : ℕ) :
    Function.Bijective ((down W).pullbackSections (Twist R (n : ℤ)) ⊤) := by
  let M := Twist R (n : ℤ)
  let g := homOfLE (le_top : outside W ≤ ⊤)
  let j := cut ((pullback (down W)).obj M) (show down W ⁻¹ᵁ outside W ≤ ⊤ from le_top)
  have comm (t : Γ(M,⊤)) : j ((down W).pullbackSections M ⊤ t) =
      (down W).pullbackSections M (outside W) (M.presheaf.map g.op t) :=
    (down W).pullbackSections_restrict M ⊤ g t
  have h := projective_extension (puncture d 0) (puncture d 1) (cover d) n
  constructor
  · intro a b e
    have x := (comm a).symm.trans ((congrArg j e).trans (comm b))
    exact (h _).unique rfl ((off_centre W M).injective x).symm
  · intro s
    obtain ⟨t,e⟩ := (off_centre W M).surjective (j s)
    obtain ⟨r,k,_⟩ := h t
    exact ⟨r,detected W n ((comm r).trans
      ((congrArg ((down W).pullbackSections M (outside W)) k).trans e))⟩

end
end EPI.Incidence.Coble.Hartogs
