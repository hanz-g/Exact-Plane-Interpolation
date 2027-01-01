import EPIPaperIActualOriginalGentleConormalPrimitiveCentral
import EPIPaperIActualOriginalGentleCentralZeroScheme
import EPIPaperIActualOriginalGentleConormalZeroFractionFibre
import EPIPaperIActualPowerSeriesProperTwoFibresIso
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic

/-! The literal original total gentle conormal is the line of a unique relative section divisor. Its primitive global section has a whole zero scheme isomorphic to the trait, not just a selected generic zero or closed point. -/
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

theorem actual_original_gentle_conormal_relative_origin_divisor
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    let M := actualOriginalGentleConormalBundle a h
    let j := actualGentleCentralToTotal V t
    let p := baseMap (gentleStrict V t) (diskMap V t)
    ∃ z : Γ(M.obj,⊤), j.pullbackSections M.obj ⊤ z ≠ 0 ∧
      let I := M.zeroIdealSheaf z
      IsIso (I.subschemeι ≫ p) ∧
      ∃ hI : I.IsRelativeEffectiveCartier p,
        mk hI.isEffectiveCartier.toInvertibleSheaf = (mk M)⁻¹ ∧
        ∃ O : Spec (.of (PowerSeries K)) ⟶ (gentleStrict V t).subscheme,
          O ≫ p = 𝟙 _ ∧ O.ker = I := by
  intro M j p
  obtain ⟨z,hz⟩ := actual_original_gentle_conormal_primitive_central a h hμ d N hi hs he data
  have hz' : z ≠ 0 := by
    intro hh
    apply hz
    rw [hh,map_zero]
  let I := M.zeroIdealSheaf z
  let f₀ := I.subschemeι ≫ p
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  let k := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Laurent K)))
  let J := I.comap j
  let r₀ := J.subschemeι ≫ F.subscheme ↘ Spec (.of K)
  let a₀ := subschemeMap J I j (I.le_map_comap j)
  have H := CurveEuler.central_square (e := rfl) data.central (gentleStrict V t)
  have H₀ : IsPullback a₀ r₀ f₀ c := I.isPullback_subschemeMap_comap p H
  have : IsIso r₀ := (actual_original_gentle_central_zero_scheme o m g data.family z hz).2
  obtain ⟨hIntegral,hFrac⟩ := actual_original_gentle_conormal_zero_fraction_fibre a h hμ d N hi hs he data z hz'
  have : IsIntegral (gentleStrict V t).subscheme := hIntegral
  have : IsIso (pullback.snd f₀ k) := hFrac
  have : IsProper p := data.family.proper
  have : IsProper f₀ := inferInstance
  have hf : IsIso f₀ :=
    actual_powerSeries_proper_two_fibre_iso f₀ a₀ r₀ (pullback.fst f₀ k)
      (pullback.snd f₀ k) H₀ (IsPullback.of_hasPullback f₀ k)
  have hI : I.IsRelativeEffectiveCartier p :=
    ⟨M.isEffectiveCartier_zeroIdealSheaf hz',inferInstance⟩
  let O := inv f₀ ≫ I.subschemeι
  have hO : O ≫ p = 𝟙 _ := by
    change (inv f₀ ≫ I.subschemeι) ≫ p = _
    rw [Category.assoc,show I.subschemeι ≫ p = f₀ from rfl,IsIso.inv_hom_id]
  have hk : O.ker = I :=
    (Scheme.Hom.ker_comp_of_isIso (inv f₀) I.subschemeι).trans I.ker_subschemeι
  exact ⟨z,hz,hf,hI,M.mk_toInvertibleSheaf_zeroIdealSheaf hz',O,hO,hk⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
