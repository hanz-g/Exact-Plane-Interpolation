import EPIPaperIActualOriginalGentleConormalGenericInjective
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Power
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The literal original gentle total conormal powers: finite free sections over the actual complete trait, with rank at least the power by the same geometric generic fibre. -/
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
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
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

theorem actual_original_gentle_conormal_power_global_free_rank_lower
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (n : ℕ) :
    let D := gentleStrict V t
    let p := baseMap D (diskMap V t)
    let overD : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨p⟩
    let M := actualOriginalGentleConormalBundle a h
    let P : InvertibleSheaf D.subscheme := M.objTensorPow n
    let G : Type u := (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens))
    let addG : AddCommMonoid G :=
      ((Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens))).str.toAddCommMonoid
    let ringR : CommRing (PowerSeries K) := inferInstance
    let modG : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule (PowerSeries K) ringR D.subscheme overD P.obj
    @Module.Finite (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modG ∧
      @Module.Free (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modG ∧
      n ≤ @Module.finrank (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modG := by
  intro D p overD M P G addG ringR modG
  let _ : D.subscheme.Over (Spec (.of (PowerSeries K))) := overD
  let _ : CommRing (PowerSeries K) := ringR
  let _ : Semiring (PowerSeries K) := ringR.toCommSemiring.toSemiring
  let _ : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG := modG
  obtain ⟨q,hq,hInt,hDom,hdeg,_⟩ :=
    actual_original_gentle_conormal_generic_injective a h hμ d N hi hs he data
  let C := FiberEquation.curve v 6 s
  let L : InvertibleSheaf C.subscheme := (InvertibleSheaf.pullback q).obj P
  let _ : P.obj.IsFinitePresentation := InvertibleSheaf.isFinitePresentation_obj P
  let _ : P.obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj P
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D.subscheme P.obj := P.property
  have : IsIntegral D.subscheme := hInt
  have : IsDominant q := hDom
  have : IsIntegral C.subscheme := hi.2
  have : IsProper (D.subscheme ↘ Spec (.of (PowerSeries K))) := data.family.proper
  have : CompactSpace D.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (D.subscheme ↘ Spec (.of (PowerSeries K)))
  have : QuasiSeparatedSpace D.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (D.subscheme ↘ Spec (.of (PowerSeries K)))
  have : IsProper (C.subscheme ↘ Spec (.of (Geometric K))) := hs.2
  have : SmoothOfRelativeDimension 1 (C.subscheme ↘ Spec (.of (Geometric K))) := hs.1
  have : RelativeDimensionLE 1 (C.subscheme ↘ Spec (.of (Geometric K))) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (C.subscheme ↘ Spec (.of (Geometric K)))
  have := finite_cohomology_of_isProper (PowerSeries K) P.obj 0
  have hFin : @Module.Finite (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modG :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv (PowerSeries K) D.subscheme P.obj)
  have hClass : mk L = mk ((InvertibleSheaf.pullback q).obj M) ^ n := by
    change mk ((InvertibleSheaf.pullback q).obj (M.objTensorPow n)) = _
    rw [← LineBundleClass.pullback_mk,mk_objTensorPow,LineBundleClass.pullback_pow,
      LineBundleClass.pullback_mk]
  have hd := congrArg (LineBundleClass.eulerDegree (Geometric K)) hClass
  rw [LineBundleClass.eulerDegree_mk,eulerDegree_pow_of_isIntegral,
    LineBundleClass.eulerDegree_mk,hdeg,mul_one] at hd
  have hχ : eulerCharBelow (Geometric K) C.subscheme (InvertibleSheaf.trivial C.subscheme).obj 2 = 0 :=
    he.euler
  rw [InvertibleSheaf.eulerDegree_def,hχ,eulerCharBelow_two] at hd
  have hLower : n ≤ Module.finrank (Geometric K) Γ(L.obj,⊤) := by
    rw [← (cohomologyZeroBaseLinearEquiv (Geometric K) C.subscheme L.obj).finrank_eq]
    omega
  have hMap : algebraMap (PowerSeries K) (Geometric K) = genericMap K :=
    IsScalarTower.algebraMap_eq (PowerSeries K) (Laurent K) (Geometric K)
  have : Module.Flat (PowerSeries K) (Geometric K) :=
    Module.Flat.trans (PowerSeries K) (Laurent K) (Geometric K)
  have hBase : IsPullback q (C.subscheme ↘ Spec (.of (Geometric K)))
      (D.subscheme ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Geometric K)))) := by
    rw [hMap]
    exact hq
  let B := globalSectionsBaseChangeLinearEquiv hBase P.obj
    (bijective_cohomologyBaseChange_zero hBase P.obj)
  have hRead (x : Γ(P.obj,⊤)) :
      B ((1 : Geometric K) ⊗ₜ[PowerSeries K] x) = q.pullbackSections P.obj ⊤ x :=
    globalSectionsBaseChangeLinearEquiv_one_tmul hBase P.obj _ x
  have hInj : Function.Injective (q.pullbackSections P.obj ⊤) :=
    q.pullbackSections_injective_of_isDominant (M := P.obj) ⊤
  have hOne : Function.Injective (fun x : Γ(P.obj,⊤) => B ((1 : Geometric K) ⊗ₜ[PowerSeries K] x)) :=
    fun x y hxy => hInj ((hRead x).symm.trans (hxy.trans (hRead y)))
  have : Module.IsTorsionFree (PowerSeries K) Γ(P.obj,⊤) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro r x hx
    by_cases hr : r = 0
    · exact Or.inl hr
    · apply Or.inr
      have hT : (algebraMap (PowerSeries K) (Geometric K) r) • ((1 : Geometric K) ⊗ₜ[PowerSeries K] x) =
          (1 : Geometric K) ⊗ₜ[PowerSeries K] (r • x) := calc
        _ = (algebraMap (PowerSeries K) (Geometric K) r) ⊗ₜ[PowerSeries K] x := by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
        _ = (r • (1 : Geometric K)) ⊗ₜ[PowerSeries K] x :=
          congrArg (fun y : Geometric K => y ⊗ₜ[PowerSeries K] x)
            (((Algebra.smul_def r (1 : Geometric K)).trans (mul_one _)).symm)
        _ = _ := TensorProduct.smul_tmul r _ _
      have hZ : (algebraMap (PowerSeries K) (Geometric K) r) •
          B ((1 : Geometric K) ⊗ₜ[PowerSeries K] x) = 0 := by
        calc
          _ = B ((algebraMap (PowerSeries K) (Geometric K) r) •
              ((1 : Geometric K) ⊗ₜ[PowerSeries K] x)) := (_root_.map_smul B _ _).symm
          _ = B ((1 : Geometric K) ⊗ₜ[PowerSeries K] (r • x)) := congrArg B hT
          _ = 0 := by rw [hx,TensorProduct.tmul_zero,map_zero]
      have hr' : algebraMap (PowerSeries K) (Geometric K) r ≠ 0 := by
        rw [hMap]
        exact fun hh => hr ((generic_inj K) (hh.trans (map_zero (genericMap K)).symm))
      apply hOne
      change B ((1 : Geometric K) ⊗ₜ[PowerSeries K] x) =
        B ((1 : Geometric K) ⊗ₜ[PowerSeries K] (0 : Γ(P.obj,⊤)))
      exact ((smul_eq_zero.mp hZ).resolve_left hr').trans (by rw [TensorProduct.tmul_zero,map_zero])
  have hFree : @Module.Free (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modG := inferInstance
  have hRank : Module.finrank (Geometric K) Γ(L.obj,⊤) =
      Module.finrank (PowerSeries K) Γ(P.obj,⊤) :=
    B.finrank_eq.symm.trans Module.finrank_baseChange
  exact ⟨hFin,hFree,hLower.trans_eq hRank⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
