import EPIPaperIActualOriginalFirstStrictSexticWeightedTensorInverse
import EPI.SeamCurveFieldProjective
import BiranIINativeSelectedAttachingTwistShift
import BiranIINativeClosedIdealLineExact
import BiranIINativeClosedLineSourceIso

/-! The actual restriction row on the very same old ten-marked surface
and strict sextic. On the rational center, the right arrow is the
adjunction unit along the actual original normalized inclusion.
The native line has not been replaced by an abstract degree -4 model. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.SmoothFiber
open BiranII.OriginalTauFirstPlaneLabels
open EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.NativeSelectedAttachingTwistShift BiranII.NativeCofinalSiteTensorFrame
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativeClosedLineSourceIso
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable (K : Type u) [Field K]

/-- The exact same weighted module as the selected marked normal H¹
cokernel (class J). Its positive degree is read through the original
tau-first label map, not the alternate projective label order. -/
abbrev originalFirstNormalWeightedLine (e : FieldOfDefinition →+* K) : (central e).Modules :=
  siteTensor ((Scheme.Modules.pullback (down (specialList e))).obj
    ((Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Option (Fin 2)) K)
        (EPI.Incidence.Coble.J.1.toNat : ℤ))))
    (ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)).sheaf

theorem actual_original_first_normal_weighted_line_frames
    (e : FieldOfDefinition →+* K) (d : Separated (specialList e)) :
    HasNativeCofinalFrames (originalFirstNormalWeightedLine K e) := by
  let T := Proj.twistingSheaf (homogeneousSubmodule (Option (Fin 2)) K)
    (EPI.Incidence.Coble.J.1.toNat : ℤ)
  let Q := (Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj T
  let p := down (specialList e)
  let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
  have hQ : HasNativeCofinalFrames Q :=
    pullback_hasNativeCofinalFrames (tauFirstPlaneIso K).inv T
      (actual_native_labelled_plane_signed_frames K _)
  have hCartier : H.IsEffectiveCartier := ExceptionalWeight.cartier d _
  have hH : HasNativeCofinalFrames H.sheaf := by
    apply ideal_hasNativeCofinalFrames H
    intro x
    obtain ⟨U,hU,a,ha,hI⟩ := hCartier x
    exact ⟨U,hU,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hI⟩
  exact actual_site_tensor_has_native_cofinal_frames ((Scheme.Modules.pullback p).obj Q) H.sheaf
    (pullback_hasNativeCofinalFrames p Q hQ) hH

variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]

/-- The actual 0→O_X→M_J→j_*j^*M_J→0, using the previous actual
Cartier tensor inverse and the literal multiplication and restriction
arrows. No assumption of global surjectivity is made. -/
theorem actual_original_first_sextic_restriction_shortExact
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W) :
    let M := originalFirstNormalWeightedLine K e
    let I := FiberEquation.center V
    ∃ (b : siteTensor M I.sheaf ≅ O (central e))
      (h : (b.inv ≫ nativeIdealLineMultiplication I M) ≫
        nativePushPullLineUnit I.subschemeι M = 0),
      (ShortComplex.mk (b.inv ≫ nativeIdealLineMultiplication I M)
        (nativePushPullLineUnit I.subschemeι M) h).ShortExact := by
  intro M I
  obtain ⟨b0⟩ := actual_original_first_sextic_weighted_tensor_inverse K V d L
  let b : siteTensor M I.sheaf ≅ O (central e) := b0
  have hM : HasNativeCofinalFrames M := actual_original_first_normal_weighted_line_frames K e d
  obtain ⟨h,hExact⟩ := actual_native_closed_ideal_line_shortExact I M hM
  let f := nativeIdealLineMultiplication I M
  let g := nativePushPullLineUnit I.subschemeι M
  let f' : O (central e) ⟶ M := b.inv ≫ f
  have hfg : f ≫ g = 0 := h
  have h' : f' ≫ g = 0 :=
    (Category.assoc b.inv f g).trans ((congrArg
      (fun z : siteTensor M I.sheaf ⟶ nativePushPullLine I.subschemeι M => b.inv ≫ z)
      hfg).trans Limits.comp_zero)
  let S := ShortComplex.mk f g h
  let T := ShortComplex.mk f' g h'
  let a : S ≅ T := ShortComplex.isoMk b (Iso.refl _) (Iso.refl _)
    (by
      change b.hom ≫ (b.inv ≫ f) = f ≫ 𝟙 _
      exact (Iso.hom_inv_id_assoc b f).trans (Category.comp_id f).symm)
    (by simp only [S,T,Iso.refl_hom,Category.id_comp,Category.comp_id])
  exact ⟨b,h',ShortComplex.shortExact_of_iso a hExact⟩

/-- On the actual normalized P¹ the right map is the actual unit for
E.inv ≫ j. The marked X, M and restriction row are unchanged.
Only the degree -4 identification of this very pulled module remains. -/
theorem actual_original_first_sextic_rational_restriction_shortExact
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (hR : CurveField.Rational V) :
    let I := FiberEquation.center V
    let M := originalFirstNormalWeightedLine K e
    ∃ E : I.subscheme ≅ ProjCoordinates.space K 1,
      E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V ∧
      let j := E.inv ≫ I.subschemeι
      j ≫ family (specialList e) = ProjCoordinates.ground K 1 ∧
      ∃ (b : siteTensor M I.sheaf ≅ O (central e))
        (h : (b.inv ≫ nativeIdealLineMultiplication I M) ≫ nativePushPullLineUnit j M = 0),
        (ShortComplex.mk (b.inv ≫ nativeIdealLineMultiplication I M)
          (nativePushPullLineUnit j M) h).ShortExact := by
  intro I M
  obtain ⟨E,hE⟩ := hR
  refine ⟨E,hE,?_⟩
  let j := E.inv ≫ I.subschemeι
  have hj : j ≫ family (specialList e) = ProjCoordinates.ground K 1 := by
    change (E.inv ≫ I.subschemeι) ≫ family (specialList e) = _
    rw [Category.assoc]
    change E.inv ≫ SmoothFiber.centerMap V = _
    rw [← hE,← Category.assoc,E.inv_hom_id,Category.id_comp]
  refine ⟨hj,?_⟩
  obtain ⟨b0,h,hExact⟩ := actual_original_first_sextic_restriction_shortExact K V d L
  let b : siteTensor M I.sheaf ≅ O (central e) := b0
  let f : O (central e) ⟶ M := b.inv ≫ nativeIdealLineMultiplication I M
  let g := nativePushPullLineUnit I.subschemeι M
  let g' := nativePushPullLineUnit j M
  let c := nativeClosedLineIsoOfSourceIso E.symm I.subschemeι M
  have hc : g ≫ c.hom = g' := nativeClosedLineIsoOfSourceIso_unit E.symm I.subschemeι M
  have hfg : f ≫ g = 0 := h
  have h' : f ≫ g' = 0 :=
    (congrArg (fun z : M ⟶ nativePushPullLine j M => f ≫ z) hc.symm).trans
      ((Category.assoc f g c.hom).symm.trans
        ((congrArg (fun z : O (central e) ⟶ nativePushPullLine I.subschemeι M => z ≫ c.hom)
          hfg).trans Limits.zero_comp))
  let S := ShortComplex.mk f g hfg
  let T := ShortComplex.mk f g' h'
  let a : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) c
    (by simp only [S,T,Iso.refl_hom,Category.id_comp,Category.comp_id])
    (by
      change 𝟙 _ ≫ g' = g ≫ c.hom
      rw [Category.id_comp,hc])
  exact ⟨b,h',ShortComplex.shortExact_of_iso a hExact⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
