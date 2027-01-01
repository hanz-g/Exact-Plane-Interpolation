import BiranIINativeWeightedLineSeamInclusion
import BiranIINativePullbackThreeToTwoTop
import BiranIIOriginalAttachingTwistingFormReadback

/-! Actual labelled attaching trace map, not only target rank.
For the SAME vertical projection p, plane comparison w, attaching
closed arrow i and true canonical eR, one choice of native direct
image and attaching-line isos makes the actual restriction of every
weighted homogeneous form the genuine deletion of the tau axis. -/
namespace BiranII.NativeLabelledWeightedAttachingFormSquare
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.NativeIdealDirectImage BiranII.NativeIdealLineMultiplication
open BiranII.NativeWeightedLineSeamInclusion BiranII.NativePullbackThreeToTwoTop
open BiranII.NativePullbackTopUnitNaturality
open BiranII.OriginalAttachingTwistingFormReadback BiranII.OriginalAttachingNativeTwistingIso
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.PolynomialDeletePivot
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_labelled_weighted_attaching_form_square
    {B E R : Scheme.{u}} (p : B ⟶ E) (i : R ⟶ B) (w : E ⟶ Proj GP)
    (eR : R ≅ Proj GL) (hRead : eR.hom ≫ jL = (i ≫ p) ≫ w)
    (H : B.IdealSheafData) (K : E.IdealSheafData) (L : B.Modules)
    (n : ℕ) (hOff : H.comap i = ⊤)
    (eL : L ≅ siteTensor ((pullback p).obj ((pullback w).obj (Proj.twistingSheaf GP (n : ℤ)))) H.sheaf)
    (eH : (pushforward p).obj H.sheaf ≅ K.sheaf)
    (hH : eH.hom ≫ K.sheafι ≫ nativeStructureDirectImage p =
      (pushforward p).map H.sheafι) :
    let T := Proj.twistingSheaf GP (n : ℤ)
    let T' := Proj.twistingSheaf GL (n : ℤ)
    let Q := (pullback w).obj T
    ∃ (eD : (pushforward p).obj L ≅ siteTensor Q K.sheaf)
      (eTrace : (pullback i).obj L ≅ (pullback eR.hom).obj T'),
      ∀ (s : Γ(L,⊤)) (F : GP n),
        (nativeIdealLineMultiplication K Q).app ⊤ (eD.hom.app ⊤ s) =
          actualNativePullSection w T ⊤ (Proj.toTwistingSheaf GP (rfl : (n : ℤ) = n) ⊤ F) →
        eTrace.hom.app ⊤ (actualNativePullSection i L ⊤ s) =
          actualNativePullSection eR.hom T' ⊤
            (Proj.toTwistingSheaf GL (rfl : (n : ℤ) = n) ⊤
              ⟨polynomialDeletePivot (k := k) (none : Option (Fin 2)) F.val,
                (projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2))).map_mem F.property⟩) := by
  intro T T' Q
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (a : Option (Fin 2)) : xs a ∈ GP 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a, Proj.basicOpen GP (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top GP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames T := proj_hasNativeCofinalFrames xs hxs hCov (n : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w T hT
  obtain ⟨eD,eZ,hZ⟩ :=
    actual_native_weighted_line_seam_inclusion p i Q H K L hQ eL eH hH hOff
  let eP := nativePullbackThreeToTwoIso i p w eR.hom jL hRead T
  let eTw : (pullback jL).obj T ≅ T' := originalLabelledAttachingTwistingIso (k := k) n
  let eTrace := eZ ≪≫ eP ≪≫ (pullback eR.hom).mapIso eTw
  refine ⟨eD,eTrace,?_⟩
  intro s F hs
  let fS := Proj.toTwistingSheaf GP (rfl : (n : ℤ) = n) ⊤ F
  let aS := actualNativePullSection w T ⊤ fS
  change ((pullback eR.hom).map eTw.hom).app ⊤
    (eP.hom.app ⊤ (eZ.hom.app ⊤ (actualNativePullSection i L ⊤ s))) = _
  rw [hZ s,hs]
  have hP := actual_native_pullback_three_to_two_top i p w eR.hom jL hRead T fS
  change eP.hom.app ⊤ (actualNativePullSection i ((pullback p).obj Q) ⊤
    (actualNativePullSection p Q ⊤ aS)) = _ at hP
  rw [hP]
  let fJ : Γ((pullback jL).obj T,⊤) := actualNativePullSection jL T ⊤ fS
  have hN := actual_native_pullback_top_unit_naturality eR.hom eTw.hom fJ
  exact hN.trans (congrArg (actualNativePullSection eR.hom T' ⊤)
    (actual_original_attaching_twisting_form_readback k n F))

end
end BiranII.NativeLabelledWeightedAttachingFormSquare
