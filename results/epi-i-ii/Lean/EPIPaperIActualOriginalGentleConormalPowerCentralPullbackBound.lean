import EPIPaperIActualOriginalGentleCentralConormalPowerHZeroLe
import BiranIINativeIsoGroundGlobalSections

/-! The original central restriction of the actual total conormal tensor power has finite sections with dimension at most n. Isolate this actual pullback line-class comparison with explicit native carriers before the final quotient rank sandwich. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

private theorem native_rank_le_transport (k : Type u) [Field k] (G Q : Type u)
    [AddCommGroup G] [AddCommGroup Q] [Module k G] [Module k Q]
    (e : G ≃ₗ[k] Q) (n : ℕ) (h : Module.finrank k Q ≤ n) :
    Module.finrank k G ≤ n := e.finrank_eq.trans_le h

private theorem native_finite_transport (k : Type u) [Field k] (C G : Type u)
    [AddCommGroup C] [AddCommGroup G] [Module k C] [Module k G]
    (e : C ≃ₗ[k] G) (h : Module.Finite k C) : Module.Finite k G := by
  let _ : Module.Finite k C := h
  exact Module.Finite.equiv e

theorem actual_original_gentle_conormal_power_central_pullback_bound
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (n : ℕ) (hn : 0 < n) :
    let D := gentleStrict V t
    let F := D ⊔ SpecialUnion.special V t
    let overF : F.subscheme.Over (Spec (.of K)) :=
      ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
    let M := actualOriginalGentleConormalBundle a h
    let P : D.subscheme.Modules := (M.objTensorPow n).obj
    let j := actualGentleCentralToTotal V t
    let A : F.subscheme.Modules := (Scheme.Modules.pullback j).obj P
    let G : Type u := (Scheme.Modules.presheaf A).obj (Opposite.op (⊤ : F.subscheme.Opens))
    let addG : AddCommGroup G :=
      ((Scheme.Modules.presheaf A).obj (Opposite.op (⊤ : F.subscheme.Opens))).str
    let modK : @Module K G (inferInstance : Semiring K) addG.toAddCommMonoid :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K)
        F.subscheme overF A
    @Module.Finite K G (inferInstance : Semiring K) addG.toAddCommMonoid modK ∧
      @Module.finrank K G (inferInstance : Semiring K) addG.toAddCommMonoid modK ≤ n := by
  intro D F overF M P j A G addG modK
  let _ : F.subscheme.Over (Spec (.of K)) := overF
  let _ : AddCommGroup G := addG
  let _ : @Module K G (inferInstance : Semiring K) addG.toAddCommMonoid := modK
  let p := baseMap D (diskMap V t)
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central D
  have : IsProper (F.subscheme ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H data.family.proper
  let L := (InvertibleSheaf.pullback j).obj M
  let Lₙ := L.objTensorPow n
  let Pj := (InvertibleSheaf.pullback j).obj (M.objTensorPow n)
  have hClass : mk Pj = mk Lₙ := by
    change mk ((InvertibleSheaf.pullback j).obj (M.objTensorPow n)) = mk (L.objTensorPow n)
    rw [← LineBundleClass.pullback_mk,mk_objTensorPow,LineBundleClass.pullback_pow,
      LineBundleClass.pullback_mk,mk_objTensorPow]
  let eL : A ≅ Lₙ.obj := (mk_eq_mk_iff.mp hClass).some
  let Q : Type u := (Scheme.Modules.presheaf Lₙ.obj).obj (Opposite.op (⊤ : F.subscheme.Opens))
  let addQ : AddCommGroup Q :=
    ((Scheme.Modules.presheaf Lₙ.obj).obj (Opposite.op (⊤ : F.subscheme.Opens))).str
  let modQ : @Module K Q (inferInstance : Semiring K) addQ.toAddCommMonoid :=
    @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K)
      F.subscheme overF Lₙ.obj
  let eΓ :=
    @BiranII.NativeIsoGroundGlobalSections.nativeActualModuleIsoGroundSections K
      (inferInstance : CommRing K) F.subscheme overF A Lₙ.obj eL
  have hUpperQ : @Module.finrank K Q (inferInstance : Semiring K) addQ.toAddCommMonoid modQ ≤ n :=
    actual_original_gentle_central_conormal_power_hzero_le o m g hμ d N hi hs he data n hn
  have hUpper : @Module.finrank K G (inferInstance : Semiring K) addG.toAddCommMonoid modK ≤ n :=
    @native_rank_le_transport K _ G Q addG addQ modK modQ eΓ n hUpperQ
  let C : Type u := @Cohomology F.subscheme A 0
  let addC : AddCommGroup C := inferInstanceAs (AddCommGroup (@Cohomology F.subscheme A 0))
  let modC : @Module K C (inferInstance : Semiring K) addC.toAddCommMonoid :=
    Scheme.Modules.cohomologyBaseModule K F.subscheme A 0
  have hFin : @Module.Finite K C (inferInstance : Semiring K) addC.toAddCommMonoid modC :=
    @Scheme.Modules.finite_cohomology_of_isProper K _ _ F.subscheme _ _ Pj.obj
      (InvertibleSheaf.isFinitePresentation_obj Pj) 0
  let eZero := @Scheme.Modules.cohomologyZeroBaseLinearEquiv K _ F.subscheme overF A
  exact ⟨@native_finite_transport K _ C G addC addG modC modK eZero hFin,hUpper⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
