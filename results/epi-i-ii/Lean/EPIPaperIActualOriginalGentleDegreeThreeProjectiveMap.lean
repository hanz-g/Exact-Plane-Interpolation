import EPIPaperIActualOriginalGentleConormalPowerOriginEvaluation
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic

/-! The original actual |3O| generators give a native map to projective plane over the true
trait; exact same z, origin, and degree-two and degree-three lifts with central nonvanishing.
This theorem provides the actual map and chart readback, not the complete basis/cubic equation. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped AlgebraicGeometry TensorProduct Matrix
open TopologicalSpace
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
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra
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

theorem actual_original_gentle_degree_three_projective_map
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let j := actualGentleCentralToTotal V t
    let p := baseMap D (diskMap V t)
    ∃ z : (Scheme.Modules.presheaf M.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
      j.pullbackSections M.obj ⊤ z ≠ 0 ∧
      let I := M.zeroIdealSheaf z
      IsIso (I.subschemeι ≫ p) ∧
      ∃ hI : I.IsRelativeEffectiveCartier p,
        mk hI.isEffectiveCartier.toInvertibleSheaf = (mk M)⁻¹ ∧
        ∃ O : Spec (.of (PowerSeries K)) ⟶ D.subscheme,
          O ≫ p = 𝟙 _ ∧ O.ker = I ∧
          let P₂ := M.objTensorPow 2
          let P₃ := M.objTensorPow 3
          ∃ x : (Scheme.Modules.presheaf P₂.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
            (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P₂.obj) ⊤
              (j.pullbackSections P₂.obj ⊤ x) ≠ 0 ∧
            ∃ y : (Scheme.Modules.presheaf P₃.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
              (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P₃.obj) ⊤
                (j.pullbackSections P₃.obj ⊤ y) ≠ 0 ∧
              let s₀ : ULift.{u,0} (Fin 3) → Γ(P₃.obj,⊤) :=
                fun i => (![tensorPowSection z 3, tmulRight M.obj x z, y] : Fin 3 → Γ(P₃.obj,⊤)) i.down
              let G : ℕ → Submodule (PowerSeries K) (MvPolynomial (ULift.{u,0} (Fin 3)) (PowerSeries K)) :=
                MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) (PowerSeries K)
              ∃ hCover : (⨆ i, P₃.obj.nonvanishingLocus (s₀ i)) = ⊤,
                let φ : D.subscheme ⟶ Proj G := P₃.projectiveMap (I := ULift.{u,0} (Fin 3)) (R := PowerSeries K)
                  s₀ ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom hCover
                φ ≫ Proj.toSpecCoeff G = p ∧
                  ∀ i : Fin 3, φ ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X (R := PowerSeries K) (ULift.up i)) =
                    P₃.obj.nonvanishingLocus (s₀ (ULift.up i)) := by
  intro D M j p
  obtain ⟨z,hz,hf,hI,hClass,O,hO,hk,hEval⟩ :=
    actual_original_gentle_conormal_power_origin_evaluation_surjective o m g hμ d N hi hs he data
  let I := M.zeroIdealSheaf z
  let P₂ := M.objTensorPow 2
  let P₃ := M.objTensorPow 3
  obtain ⟨_,x,_,hx⟩ := hEval 1 (by decide)
  obtain ⟨_,y,hyGen,hy⟩ := hEval 2 (by decide)
  let s₀ : ULift.{u,0} (Fin 3) → Γ(P₃.obj,⊤) :=
    fun i => (![tensorPowSection z 3, tmulRight M.obj x z, y] : Fin 3 → Γ(P₃.obj,⊤)) i.down
  have : IsProper p := data.family.proper
  have : IsClosedImmersion O := O.isClosedImmersion_of_comp_eq_id hO
  have hRange : (I.support : Set D.subscheme) = Set.range O := by
    change (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).support : Set D.subscheme) = Set.range O
    rw [← hk,Scheme.Hom.support_ker,O.isClosedEmbedding.isClosed_range.closure_eq]
  have hY : O ⁻¹ᵁ P₃.obj.nonvanishingLocus y = ⊤ :=
    (O.nonvanishingLocus_pullbackSections y).symm.trans hyGen
  have hCover : (⨆ i, P₃.obj.nonvanishingLocus (s₀ i)) = ⊤ := by
    apply top_unique
    intro q hq
    by_cases hzq : q ∈ M.obj.nonvanishingLocus z
    · apply Opens.mem_iSup.mpr
      refine ⟨ULift.up (0 : Fin 3),?_⟩
      change q ∈ (TauCeti.tensorPow M.obj 3).nonvanishingLocus (tensorPowSection z 3)
      rw [Scheme.Modules.nonvanishingLocus_tensorPowSection z (by decide : 0 < (3 : ℕ))]
      exact hzq
    · have hqI : q ∈ I.support := by
        by_contra hq'
        exact hzq ((M.notMem_support_zeroIdealSheaf_iff z q).mp hq')
      have hqI' : q ∈ (I.support : Set D.subscheme) := hqI
      rw [hRange] at hqI'
      obtain ⟨u,rfl⟩ := hqI'
      apply Opens.mem_iSup.mpr
      refine ⟨ULift.up (2 : Fin 3),?_⟩
      change u ∈ O ⁻¹ᵁ P₃.obj.nonvanishingLocus y
      rw [hY]
      exact Opens.mem_top u
  refine ⟨z,hz,hf,hI,hClass,O,hO,hk,x,hx,y,hy,hCover,?_⟩
  refine ⟨P₃.projectiveMap_appTop_toSpecCoeff (I := ULift.{u,0} (Fin 3)) (R := PowerSeries K) s₀ hCover p,?_⟩
  intro i
  exact P₃.projectiveMap_preimage_basicOpen (I := ULift.{u,0} (Fin 3)) (R := PowerSeries K) s₀ _ hCover (ULift.up i)

end
end EPI.Incidence.Coble.ActualSecondGeometry
