import EPIPaperIActualOriginalGentleCentralBridgeSectionsInjective
import EPIPaperIEulerGround
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import EPIActualSurfaceScalars

/-! The literal original central conormal has exactly one global section dimension. The actual bridge is trivialized by the primitive total section and the two labelled seams make the bridge restriction injective on all central sections. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal special gentlePiece gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

open EPI.Incidence.Coble.OldNodes (CopiesOf inj star)
open EPI.Incidence.Coble.ModifiedCentre (seam)

theorem actual_original_gentle_central_conormal_hzero_one
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t))
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hz : (actualGentleCentralToTotal V t).pullbackSections
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0) :
    let F := gentleStrict V t ⊔ SpecialUnion.special V t
    let _ : F.subscheme.Over (Spec (.of K)) :=
      ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
    let M := actualOriginalGentleConormalBundle a h
    let L := (InvertibleSheaf.pullback (actualGentleCentralToTotal V t)).obj M
    Module.finrank K Γ(L.obj,⊤) = 1 := by
  intro F overF M L
  let _ : F.subscheme.Over (Spec (.of K)) := overF
  let C := (FiberEquation.center V).subscheme
  let _ : C.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  let j := actualGentleCentralToTotal V t
  let w := actualGentleCentralBridge o g
  let B := (InvertibleSheaf.pullback w).obj L
  let B' := (InvertibleSheaf.pullback (actualOriginalGentleBridgeComponent g)).obj M
  let zb : Γ(B'.obj,⊤) := Hartogs.pullTop (actualOriginalGentleBridgeComponent g) M.obj z
  obtain ⟨_,hb,_,_,_⟩ := actual_original_gentle_central_factors o g
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hBridge⟩ :=
    actual_original_gentle_primitive_component_zeros o m g c z hz
  have hwf : w ≫ F.subschemeι = θ := IsClosedImmersion.lift_fac _ _ _
  have hGround : w ≫ F.subscheme ↘ Spec (.of K) = SmoothFiber.centerMap V := by
    change w ≫ F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K) = _
    rw [← Category.assoc,hwf]
    change θ ≫ diskMap V t ≫ CurveEuler.fieldMap K =
      (FiberEquation.center V).subschemeι ≫ BlowCenter.family (specialList e)
    rw [diskMap,← Category.assoc,← Category.assoc,g.gentle.2.1,RulingPoint.centerIn,
      Category.assoc _ t (BlowCenter.family W),h.square.w,Category.assoc,Category.assoc,
      CurveEuler.closed_base,Category.comp_id]
  let _ : w.IsOver (Spec (.of K)) := ⟨hGround⟩
  have hClass : mk B = mk B' := calc
    _ = LineBundleClass.pullback w (mk L) := (LineBundleClass.pullback_mk w L).symm
    _ = LineBundleClass.pullback w (LineBundleClass.pullback j (mk M)) :=
      congrArg (LineBundleClass.pullback w) (LineBundleClass.pullback_mk j M).symm
    _ = LineBundleClass.pullback (w ≫ j) (mk M) := LineBundleClass.pullback_comp w j _
    _ = _ := (congrArg (fun k => LineBundleClass.pullback k (mk M)) hb).trans
      (LineBundleClass.pullback_mk _ M)
  have hBzero : B'.zeroIdealSheaf zb = ⊤ := hBridge
  have hTrivB' : mk B' = 1 :=
    LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus zb (by
      intro x _
      apply (B'.notMem_support_zeroIdealSheaf_iff zb x).mp
      rw [hBzero,Scheme.IdealSheafData.support_top]
      exact (show x ∉ (∅ : Set ↥C) from Set.notMem_empty x))
  have hTriv : mk B = mk (InvertibleSheaf.trivial C) := hClass.trans (hTrivB'.trans mk_trivial.symm)
  let eB := (mk_eq_mk_iff.mp hTriv).some
  have : IsIntegral C := IntegralFiber.integral_center a
  have : IsProper (C ↘ Spec (.of K)) := SmoothFiber.center_proper V
  have hConst := C.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace K
  have hDimB : Module.finrank K Γ(B.obj,⊤) = 1 := calc
    _ = Module.finrank K (Cohomology B.obj 0) := (cohomologyZeroBaseLinearEquiv K C B.obj).finrank_eq.symm
    _ = Module.finrank K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
      (cohomologyBaseLinearEquivOfIso K eB 0).finrank_eq
    _ = 1 := (finrank_cohomology_zero_trivial_eq_one_iff_bijective K).mpr hConst
  have : Module.Finite K Γ(B.obj,⊤) := Module.finite_of_finrank_eq_succ hDimB
  let R : Γ(L.obj,⊤) →ₗ[K] Γ(B.obj,⊤) := {
    toFun := Hartogs.pullTop w L.obj
    map_add' := map_add (w.pullbackSections L.obj ⊤)
    map_smul' := by
      intro r s
      change Hartogs.pullTop w L.obj (baseRingToGlobalSections K F.subscheme r • s) =
        baseRingToGlobalSections K C r • Hartogs.pullTop w L.obj s
      rw [Hartogs.pullTop_smul,Scheme.Hom.appTop_baseRingToGlobalSections] }
  have hInj : Function.Injective R := by
    change Function.Injective (Hartogs.pullTop w L.obj)
    exact actual_original_gentle_central_bridge_sections_injective o g
  have hUpper : Module.finrank K Γ(L.obj,⊤) ≤ 1 :=
    (R.finrank_le_finrank_of_injective hInj).trans_eq hDimB
  have : Module.Finite K Γ(L.obj,⊤) := Module.Finite.of_injective R hInj
  have hLower : 0 < Module.finrank K Γ(L.obj,⊤) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨Hartogs.pullTop j M.obj z,hz⟩
  omega

end
end EPI.Incidence.Coble.ActualSecondGeometry
