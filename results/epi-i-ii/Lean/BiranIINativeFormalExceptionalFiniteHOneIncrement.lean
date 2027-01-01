import BiranIIOriginalFirstSelectedFormalExceptionalTrace
import BiranIIOriginalSelectedPlaneHomogeneousSections
import BiranIINativeClosedImmersionCohomology
import BiranIINativeClosedLineSourceIso
import BiranIINativeClosedIdealLineExact
import BiranIINativeFormalClosedVerticalMarkedRoster
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Low-degree finiteness for the actual formal exceptional
restriction, using its already checked same-projective-plane
trace. The DVR action genuinely factors through the closed
residue on the actual E_i. This is the exact finite H¹ weight
increment via the native short exact line row, not a global
proper-coherent finiteness assumption. -/
namespace BiranII.NativeFormalExceptionalFiniteHOneIncrement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstSelectedFormalExceptionalTrace
open BiranII.OriginalSelectedPlaneHomogeneousSections
open BiranII.NativeClosedImmersionCohomology BiranII.NativeClosedLineSourceIso
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativeFormalClosedVerticalMarkedRoster
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_formal_exceptional_trace_closed_HZero_finite
    (k : Type u) [Field k] {T Z B : Scheme.{u}}
    (pZ : T ⟶ Z) (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (j : B ⟶ Z) (r : B ⟶ Spec (CommRingCat.of k))
    (K : T.IdealSheafData) (Q : T.Modules) (n : ℕ)
    (h : Comparison k pZ rT j r K Q n) :
    let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
    Module.Finite (PowerSeries k) (Cohomology (nativePushPullLine K.subschemeι Q) 0) := by
  intro overT
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := overT
  obtain ⟨jF,e,_hF₁,hF₂,_HF,hClosed,hK,hg,⟨eLine⟩⟩ := h
  let _ : IsClosedImmersion jF := hClosed
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨r⟩
  let _ : B.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨jF ≫ rT⟩
  let _ : jF.IsOver (Spec (CommRingCat.of (PowerSeries k))) := ⟨rfl⟩
  let M := (Scheme.Modules.pullback jF).obj Q
  let Tw := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n:ℤ)
  let N := (Scheme.Modules.pullback e.hom).obj Tw
  obtain ⟨_eT,eΓ,_hValue⟩ := actual_original_selected_plane_homogeneous_sections k n e.hom r hg
  let _ : Module.Finite k (planeGrading k n) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) k n)
  let eΓ₀ := (cohomologyZeroBaseLinearEquiv k B N).symm
  let eL := (cohomologyBaseLinearEquivOfIso k eLine 0).symm
  let _ : Module.Finite k (Cohomology M 0) :=
    Module.Finite.equiv (eΓ.trans (eΓ₀.trans eL))
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff : PowerSeries k →+* k).toAlgebra
  let _ : Module.Finite (PowerSeries k) k := actual_native_formal_residue_finite k
  let _ : IsScalarTower (PowerSeries k) k (Cohomology M 0) :=
    Scheme.Modules.isScalarTower_cohomology_of_comp_eq hF₂.symm M 0
  let _ : Module.Finite (PowerSeries k) (Cohomology M 0) :=
    Module.Finite.trans k (Cohomology M 0)
  let jK := K.subschemeι
  have hk : jF.ker = jK.ker := hK.trans K.ker_subschemeι.symm
  let t : B ⟶ K.subscheme := IsClosedImmersion.lift jK jF hk.ge
  have ht : t ≫ jK = jF := IsClosedImmersion.lift_fac jK jF hk.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq jF jK t ht hk
  let eQ : nativePushPullLine jK Q ≅ nativePushPullLine jF Q :=
    nativeClosedLineIsoOfSourceIso (asIso t) jK Q ≪≫
      eqToIso (congrArg (fun f : B ⟶ T => nativePushPullLine f Q) ht)
  let eP := nativeCohomologyPushforwardBaseLinearEquiv jF (PowerSeries k) M 0
  let eQ₀ := cohomologyBaseLinearEquivOfIso (PowerSeries k) eQ 0
  exact Module.Finite.equiv (eP.symm.trans eQ₀.symm)

theorem actual_native_formal_exceptional_trace_HOne_finite_increment
    (k : Type u) [Field k] {T Z B : Scheme.{u}}
    (pZ : T ⟶ Z) (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (j : B ⟶ Z) (r : B ⟶ Spec (CommRingCat.of k))
    (K : T.IdealSheafData) (Q : T.Modules) (n : ℕ)
    (h : Comparison k pZ rT j r K Q n) (hQ : HasNativeCofinalFrames Q) :
    let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
    Module.Finite (PowerSeries k) (Cohomology Q 1) →
      Module.Finite (PowerSeries k) (Cohomology (siteTensor Q K.sheaf) 1) := by
  intro overT hOld
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := overT
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K Q hQ
  let S := ShortComplex.mk (nativeIdealLineMultiplication K Q) (nativePushPullLineUnit K.subschemeι Q) hz
  let _ : Module.Finite (PowerSeries k) (Cohomology S.X₃ 0) :=
    actual_native_formal_exceptional_trace_closed_HZero_finite k pZ rT j r K Q n h
  let _ : Module.Finite (PowerSeries k) (Cohomology S.X₂ 1) := hOld
  exact finite_cohomology_X₁ (PowerSeries k) T hS 0 1 rfl

end
end BiranII.NativeFormalExceptionalFiniteHOneIncrement
