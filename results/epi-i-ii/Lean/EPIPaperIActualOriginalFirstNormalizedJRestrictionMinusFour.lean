import EPIPaperIActualOriginalFirstSexticOldHyperplane
import EPIPaperIActualOriginalFirstNormalizedJExceptionalConductorLine
import EPIPaperIActualOriginalFirstSexticRestrictionShortExact
import BiranIINativeSignedProjTensorIso
import EPIActualNativePullbackTensorCofinalIso
import BiranIINativeSelectedAttachingTwistShift

/-! The same actual marked strict sextic normalization has the literal
old J=(6;2^10) line restricting to O(36)⊗O(-40)=O(-4).
Both factors use the exact same original E and plane-map equality.
The tensor comparison is the actual native pullback of the old line,
not an equality of degrees or a replacement normal module. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.OriginalTauFirstPlaneLabels BiranII.NativeSelectedAttachingTwistShift
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

/-- The exact native restriction isomorphism, for the same supplied E
and its actual original marked plane map. The separated old marks
are recovered from the original incidence injection. -/
def actualOriginalFirstNormalizedJRestrictionIso
    (V : LocalDisk.Cover Y s)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hMap : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) :
    (Scheme.Modules.pullback (E.inv ≫ (FiberEquation.center V).subschemeι)).obj
      (originalFirstNormalWeightedLine K e) ≅
      Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) (-4) := by
  let P := ProjCoordinates.space K 1
  let G := homogeneousSubmodule (Fin 2) K
  let T := Proj.twistingSheaf (homogeneousSubmodule (Option (Fin 2)) K) (6 : ℤ)
  let Q := (Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj T
  let p := BlowCenter.down (specialList e)
  let j : P ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
  let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
  let D := (Scheme.Modules.pullback p).obj Q
  let Lpos := Proj.twistingSheaf G (36 : ℤ)
  let Lneg := Proj.twistingSheaf G (-40)
  have d : Separated (specialList e) := by
    intro i k hik
    have hn : specialList e i ≠ specialList e k := by
      intro h
      exact hik (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
    exact ⟨b,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.symm)⟩
  have hQ : HasNativeCofinalFrames Q :=
    pullback_hasNativeCofinalFrames (tauFirstPlaneIso K).inv T
      (actual_native_labelled_plane_signed_frames K 6)
  have hCartier : H.IsEffectiveCartier := ExceptionalWeight.cartier d _
  have hH : HasNativeCofinalFrames H.sheaf := by
    apply ideal_hasNativeCofinalFrames H
    intro x
    obtain ⟨U,hU,a,ha,hI⟩ := hCartier x
    exact ⟨U,hU,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hI⟩
  let a := Classical.choice (actual_native_pullback_tensor_iso_of_cofinal_frames j D H.sheaf
    (pullback_hasNativeCofinalFrames p Q hQ) hH)
  let b : (Scheme.Modules.pullback j).obj D ≅ Lpos :=
    actualOriginalFirstSexticOldHyperplaneIso K V E hMap 6
  let c : Lneg ≅ (Scheme.Modules.pullback j).obj H.sheaf :=
    Classical.choose (actual_original_first_normalized_J_exceptional_conductor_line K e E hMap)
  let xs : Fin 2 → MvPolynomial (Fin 2) K := MvPolynomial.X
  have hxs (i : Fin 2) : xs i ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule i
  have hcov : (⨆ i, Proj.basicOpen G (xs i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  let μ : siteTensor Lpos Lneg ≅ Proj.twistingSheaf G (-4) :=
    Proj.twistingSheaf.nativeSignedProjTensorIso xs hxs hcov (36 : ℤ) (-40)
  exact a ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft P.sheaf (N := (Scheme.Modules.pullback j).obj H.sheaf) b ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight P.sheaf (M := Lpos) c.symm ≪≫ μ

/-- Same one E from the original complete geometric data, now with
the entire native old J line restricting to O(-4). -/
theorem actual_original_first_normalized_J_restriction
    (V : LocalDisk.Cover Y s) (a : FiberEquation.Complete V W)
    (b : ProperBridge.Complete V) :
    ∃ E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1,
      E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V ∧
      (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
        actualOriginalMarkedSexticToPlane K e ∧
      Nonempty ((Scheme.Modules.pullback (E.inv ≫ (FiberEquation.center V).subschemeι)).obj
        (originalFirstNormalWeightedLine K e) ≅
        Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) (-4)) := by
  obtain ⟨E,hGround,hMap⟩ := actual_original_first_sextic_normalized_plane_map K a b
  exact ⟨E,hGround,hMap,⟨actualOriginalFirstNormalizedJRestrictionIso K V E hMap⟩⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
