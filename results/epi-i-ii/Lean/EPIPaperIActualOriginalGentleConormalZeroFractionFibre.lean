import EPIPaperIActualOriginalGentleConormalZeroGeometricFibre
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! Descend the actual single geometric zero of the original gentle conormal to its literal Laurent fraction-field fibre, by fpqc descent of the same zero scheme. -/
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
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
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

theorem actual_original_gentle_conormal_zero_fraction_fibre
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤)) (hz : z ≠ 0) :
    let M := actualOriginalGentleConormalBundle a h
    let I := M.zeroIdealSheaf z
    let p := I.subschemeι ≫ baseMap (gentleStrict V t) (diskMap V t)
    let k := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Laurent K)))
    IsIntegral (gentleStrict V t).subscheme ∧ IsIso (pullback.snd p k) := by
  intro M I p k
  obtain ⟨q,hq,hIntegral,hIso⟩ :=
    actual_original_gentle_conormal_zero_geometric_fibre a h hμ d N hi hs he data z hz
  let c := Spec.map (CommRingCat.ofHom (algebraMap (Laurent K) (Geometric K)))
  let j := (I.comap q).subschemeι ≫ curveMap v 6 s
  let b := subschemeMap (I.comap q) I q (I.le_map_comap q)
  have hc : c ≫ k = PlaneBase.ofRing (genericMap K) := by
    change Spec.map (CommRingCat.ofHom (algebraMap (Laurent K) (Geometric K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Laurent K))) =
      Spec.map (CommRingCat.ofHom (genericMap K))
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,genericMap]
  have H : IsPullback b j p (c ≫ k) := by
    rw [hc]
    exact I.isPullback_subschemeMap_comap (baseMap (gentleStrict V t) (diskMap V t)) hq
  have hw : b ≫ p = (j ≫ c) ≫ k := by
    rw [Category.assoc]
    exact H.w
  let w := pullback.lift b (j ≫ c) hw
  have hf : w ≫ pullback.fst p k = b := pullback.lift_fst _ _ _
  have hg : w ≫ pullback.snd p k = j ≫ c := pullback.lift_snd _ _ _
  have Hout : IsPullback (w ≫ pullback.fst p k) j p (c ≫ k) := by
    rw [hf]
    exact H
  have Hcart : IsPullback w j (pullback.snd p k) c :=
    Hout.of_right hg (IsPullback.of_hasPullback p k)
  have hf' : Flat c := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (Laurent K) (Geometric K)))
  have hs' : Surjective c := ⟨fun x => ⟨star (Geometric K),Subsingleton.elim _ _⟩⟩
  have hqc : QuasiCompact c := inferInstance
  refine ⟨hIntegral,?_⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) Hcart.flip ⟨⟨hs',hf'⟩,hqc⟩ hIso

end
end EPI.Incidence.Coble.ActualSecondGeometry
