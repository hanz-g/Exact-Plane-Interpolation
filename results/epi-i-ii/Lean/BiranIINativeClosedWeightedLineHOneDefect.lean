import BiranIINativeOldWeightedHOneTransfer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact H¹ defect of the actual weighted ideal line on the original
base. The rank is the literal native closed evaluation, and the
dimension comes from the genuine Ext-based long exact sequence.
Only finite actual base H¹ and fat-quotient global sections, plus
the actual quotient flasqueness, are used. -/
namespace BiranII.NativeClosedWeightedLineHOneDefect
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativeOldWeightedHOneTransfer
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeHOneGlobalCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_weighted_line_HOne_defect
    (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (K : Y.IdealSheafData) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hJet : Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤))
    (hOld : FiniteDimensional k (Cohomology D₀ 1))
    (hF : (nativePushPullLine K.subschemeι D₀).presheaf.IsFlasque) :
    FiniteDimensional k (Cohomology (siteTensor D₀ K.sheaf) 1) ∧
      Module.finrank k (Cohomology (siteTensor D₀ K.sheaf) 1) +
        Module.finrank k (LinearMap.range (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι D₀))) =
      Module.finrank k (Cohomology D₀ 1) +
        Module.finrank k Γ(nativePushPullLine K.subschemeι D₀,⊤) := by
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K D₀ hD₀
  let S := ShortComplex.mk (nativeIdealLineMultiplication K D₀)
    (nativePushPullLineUnit K.subschemeι D₀) hz
  have hS₀ : S.ShortExact := hS
  have hFin : FiniteDimensional k (Cohomology S.X₁ 1) :=
    actual_native_closed_weighted_line_HOne_finite k K D₀ hD₀ hJet hOld
  let _ : Module.Finite k (Cohomology S.X₁ 1) := hFin
  let _ : Module.Finite k (Cohomology S.X₂ 1) := hOld
  let _ : Module.Finite k Γ(S.X₃,⊤) := hJet
  let eD := cohomologyZeroBaseLinearEquiv k Y S.X₂
  let eQ := cohomologyZeroBaseLinearEquiv k Y S.X₃
  let _ : Module.Finite k (Cohomology S.X₃ 0) := Module.Finite.equiv eQ.symm
  let f := cohomologyMapBaseLinear k Y S.g 0
  let δ := cohomologyδBaseLinear k Y hS₀ 0 1 rfl
  let g := cohomologyMapBaseLinear k Y S.f 1
  let F := nativeActualGroundSectionsMap k S.g
  have hE₁ : Function.Exact f δ :=
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k Y hS₀ 0
  have hE₂ : Function.Exact δ g := by
    rw [show ⇑δ = ⇑(cohomologyδ hS₀ 0 1 rfl) from
        coe_cohomologyδBaseLinear k Y hS₀ 0 1 rfl,
      show ⇑g = ⇑(cohomologyMap S.f 1) from
        coe_cohomologyMapBaseLinear k Y S.f 1]
    exact exact_cohomologyδ_cohomologyMap hS₀ 0 1 rfl
  have hZero : Subsingleton (Cohomology S.X₃ 1) :=
    actual_native_flasque_HOne_subsingleton S.X₃ hF
  have hSur : Function.Surjective g := by
    intro y
    have h : cohomologyMap S.g 1 y = 0 := Subsingleton.elim _ _
    obtain ⟨x,hx⟩ := (exact_cohomologyMap_cohomologyMap hS₀ 1 y).mp h
    exact ⟨x,by simpa only [g,coe_cohomologyMapBaseLinear] using hx⟩
  have hDimδ := δ.finrank_range_add_finrank_ker
  rw [hE₁.linearMap_ker_eq] at hDimδ
  have hDimg := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSur,_root_.finrank_top,hE₂.linearMap_ker_eq] at hDimg
  have hsq (z : Cohomology S.X₂ 0) : eQ (f z) = F (eD z) :=
    cohomologyZeroBaseLinearEquiv_naturality k Y S.g z
  have hRange : (LinearMap.range f).map eQ.toLinearMap = LinearMap.range F := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨eD x,(hsq x).symm⟩
    · rintro ⟨x,rfl⟩
      refine ⟨f (eD.symm x),⟨eD.symm x,rfl⟩,?_⟩
      change eQ (f (eD.symm x)) = F x
      rw [hsq,eD.apply_symm_apply]
  have hRank : Module.finrank k (LinearMap.range f) = Module.finrank k (LinearMap.range F) := by
    rw [← hRange]
    exact (eQ.submoduleMap (LinearMap.range f)).finrank_eq
  have hDimδ' : Module.finrank k (LinearMap.range δ) +
      Module.finrank k (LinearMap.range f) = Module.finrank k (Cohomology S.X₃ 0) :=
    hDimδ
  have hDimg' : Module.finrank k (Cohomology S.X₂ 1) +
      Module.finrank k (LinearMap.range δ) = Module.finrank k (Cohomology S.X₁ 1) :=
    hDimg
  have hQdim : Module.finrank k (Cohomology S.X₃ 0) = Module.finrank k Γ(S.X₃,⊤) :=
    eQ.finrank_eq
  refine ⟨hFin,?_⟩
  change Module.finrank k (Cohomology S.X₁ 1) + Module.finrank k (LinearMap.range F) =
    Module.finrank k (Cohomology S.X₂ 1) + Module.finrank k Γ(S.X₃,⊤)
  omega
end
end BiranII.NativeClosedWeightedLineHOneDefect
