import BiranIINativeFormalExceptionalFiniteHOneIncrement
import EPISharedNativeOriginalSignedPlaneHigherZero
import EPISharedNativeOriginalSignedPlaneHOneZero
import BiranIINativeSchemeIsoPullbackCohomology

/-! The formal exceptional restriction has vanishing positive cohomology. The closed arrow carries O(n) on the Option(Fin2) plane for n ≥ 0. The weighted line sequence gives the DVR-linear increment equivalence in degree d+2. -/
namespace BiranII.NativeFormalExceptionalHigherIncrement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstSelectedFormalExceptionalTrace
open BiranII.NativeClosedImmersionCohomology BiranII.NativeClosedLineSourceIso
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativeSchemeIsoPullbackCohomology
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalTauFirstPositiveTwisting
open EPIShared.NativeOriginalSignedPlaneHOneZero EPIShared.NativeOriginalSignedPlaneHigherZero
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_formal_exceptional_trace_closed_positive_zero
    (k : Type u) [Field k] {T Z B : Scheme.{u}}
    (pZ : T ⟶ Z) (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (j : B ⟶ Z) (r : B ⟶ Spec (CommRingCat.of k))
    (K : T.IdealSheafData) (Q : T.Modules) (n : ℕ)
    (h : Comparison k pZ rT j r K Q n) (q : ℕ) :
    Subsingleton (Cohomology (nativePushPullLine K.subschemeι Q) (q+1)) := by
  obtain ⟨jF,e,_hF₁,_hF₂,_HF,hClosed,hK,hg,⟨eLine⟩⟩ := h
  let _ : IsClosedImmersion jF := hClosed
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) k
  let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let Tw : (Proj H).Modules := Proj.twistingSheaf H (n:ℤ)
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨r⟩
  let _ : (Proj H).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) H⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hg⟩
  have hTw : Subsingleton (Cohomology Tw (q+1)) := by
    cases q with
    | zero =>
      let eP := tauFirstPlaneIso k
      let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
      let _ : eP.hom.IsOver (Spec (CommRingCat.of k)) := ⟨tau_first_plane_iso_over_ground k⟩
      obtain ⟨eT,_hT⟩ := actual_original_tau_first_positive_twisting_rename k n
      let F := nativeSchemeIsoPullbackCohomologyEquiv k eP
        (Proj.twistingSheaf G (n:ℤ)) Tw eT.symm 1
      exact F.toEquiv.subsingleton_congr.mpr (actual_original_signed_plane_HOne_zero k (n:ℤ))
    | succ a =>
      exact actual_original_option_plane_positive_higher_zero k n a
  let M := (Scheme.Modules.pullback jF).obj Q
  let eC := nativeSchemeIsoPullbackCohomologyEquiv k e Tw M eLine (q+1)
  have hM : Subsingleton (Cohomology M (q+1)) := eC.toEquiv.subsingleton_congr.mpr hTw
  let jK := K.subschemeι
  have hk : jF.ker = jK.ker := hK.trans K.ker_subschemeι.symm
  let t : B ⟶ K.subscheme := IsClosedImmersion.lift jK jF hk.ge
  have ht : t ≫ jK = jF := IsClosedImmersion.lift_fac jK jF hk.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq jF jK t ht hk
  let eQ : nativePushPullLine jK Q ≅ nativePushPullLine jF Q :=
    nativeClosedLineIsoOfSourceIso (asIso t) jK Q ≪≫
      eqToIso (congrArg (fun f : B ⟶ T => nativePushPullLine f Q) ht)
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  let _ : B.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨jF ≫ rT⟩
  let _ : jF.IsOver (Spec (CommRingCat.of (PowerSeries k))) := ⟨rfl⟩
  let eP := nativeCohomologyPushforwardBaseLinearEquiv jF (PowerSeries k) M (q+1)
  let eQ₀ := cohomologyBaseLinearEquivOfIso (PowerSeries k) eQ (q+1)
  exact (eQ₀.trans eP).toEquiv.subsingleton_congr.mpr hM

theorem actual_native_formal_exceptional_trace_higher_increment
    (k : Type u) [Field k] {T Z B : Scheme.{u}}
    (pZ : T ⟶ Z) (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (j : B ⟶ Z) (r : B ⟶ Spec (CommRingCat.of k))
    (K : T.IdealSheafData) (Q : T.Modules) (n : ℕ)
    (h : Comparison k pZ rT j r K Q n) (hQ : HasNativeCofinalFrames Q) (d : ℕ) :
    let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
    ∃ E : Cohomology (siteTensor Q K.sheaf) (d+2) ≃ₗ[PowerSeries k] Cohomology Q (d+2),
      ∀ x, E x = cohomologyMapBaseLinear (PowerSeries k) T (nativeIdealLineMultiplication K Q) (d+2) x := by
  intro overT
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := overT
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K Q hQ
  let S := ShortComplex.mk (nativeIdealLineMultiplication K Q) (nativePushPullLineUnit K.subschemeι Q) hz
  have hS₀ : S.ShortExact := hS
  have h₀ : Subsingleton (Cohomology S.X₃ (d+1)) :=
    actual_native_formal_exceptional_trace_closed_positive_zero k pZ rT j r K Q n h d
  have h₁ : Subsingleton (Cohomology S.X₃ (d+2)) :=
    actual_native_formal_exceptional_trace_closed_positive_zero k pZ rT j r K Q n h (d+1)
  let f := cohomologyMapBaseLinear (PowerSeries k) T S.f (d+2)
  have hf : Function.Bijective f := by
    simpa only [f,coe_cohomologyMapBaseLinear] using
      (cohomologyMap_f_bijective hS₀ (d+1) (d+2) rfl h₀ h₁)
  exact ⟨LinearEquiv.ofBijective f hf,fun x => rfl⟩

end
end BiranII.NativeFormalExceptionalHigherIncrement
