import EPIPaperIModifiedTotals
import EPIPaperIRulingInfinity
import EPI.SeamCenterMeetClassified

/-! The original unique moving crossing P has its actual integral
section in the first radial window, off the second center. Lift the
same section through the real second modification and read both strict
curve ideals and the original generic marked coordinates. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.ModifiedCentre (swiftStrict gentleStrict)
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {P : Fin 2 → Geometric K}
variable {r : (Fin 2 → PowerSeries K) × PowerSeries K}

theorem actual_original_marked_crossing_physical_section
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (c : Through V P r) :
    ∃ (L : ProjectiveMarks.Window W 0)
      (b : SpecOf (PowerSeries K) ⟶ SpecOf (RadialChart.RingOf L 1))
      (z : SpecOf (PowerSeries K) ⟶ AlphaActualSecond V t),
      b ≫ RadialChart.within L 1 = ofRing (MvPolynomial.eval r.1) ∧
      z ≫ alphaActualSecondProjection V t =
        b ≫ RadialChart.entry (ProjectiveMarks.lifted a.family.changes) L 1 ∧
      z ≫ alphaActualSecondProjection V t ≫ BlowCenter.family W = 𝟙 _ ∧
      (alphaActualSecondExceptionalIdeal V t).comap z = ⊤ ∧
      (swiftStrict V t).comap z = ⊥ ∧ (gentleStrict V t).comap z = ⊥ ∧
      (∀ k, genericMap K (MvPolynomial.eval r.1 (radial (W 0) 1 (X k))) = P k) := by
  let R := PowerSeries K
  let d := ProjectiveMarks.lifted a.family.changes
  let L := chooseAll d 0
  let ρ : Polys R →+* R := MvPolynomial.eval r.1
  let w (k : Fin 2) := r.1 0 * ray 1 (r.1 1) k + W 0 k
  have hρ : ρ.comp (radial (W 0) 1) = MvPolynomial.eval w := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp only [RingHom.comp_apply,radial_C,ρ,eval_C]
    · intro k
      by_cases hk : k = 1
      · simp only [RingHom.comp_apply,radial_X,ρ,w,PlaneBlowup.ray,ite_eq_left hk,map_add,map_mul,map_one,eval_X,eval_C]
      · simp only [RingHom.comp_apply,radial_X,ρ,w,PlaneBlowup.ray,ite_eq_right hk,map_add,map_mul,eval_X,eval_C]
  have hRed : PowerSeries.constantCoeff ∘ r.1 = 0 := c.fast.1
  have hz : PowerSeries.constantCoeff (r.1 0) = 0 := congrFun hRed 0
  have hw : PowerSeries.constantCoeff ∘ w = PowerSeries.constantCoeff ∘ W 0 := by
    funext k
    simp only [w,Function.comp_apply,map_add,map_mul,hz,zero_mul,zero_add]
  have hMask : PowerSeries.constantCoeff (ρ (RadialChart.filterPoly L 1)) = 1 := by
    calc
      _ = PowerSeries.constantCoeff (MvPolynomial.eval w L.mask) :=
        congrArg PowerSeries.constantCoeff (congrArg (fun f => f L.mask) hρ)
      _ = MvPolynomial.eval (PowerSeries.constantCoeff ∘ W 0)
          (MvPolynomial.map PowerSeries.constantCoeff L.mask) := map_value hw _
      _ = PowerSeries.constantCoeff (MvPolynomial.eval (W 0) L.mask) := (map_value rfl _).symm
      _ = 1 := by rw [L.one,map_one]
  have hMaskUnit : IsUnit (ρ (RadialChart.filterPoly L 1)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hMask.symm ▸ isUnit_one)
  let σ : RadialChart.RingOf L 1 →+* R :=
    IsLocalization.Away.lift (RadialChart.filterPoly L 1) hMaskUnit
  let b := ofRing σ
  have hWithin : b ≫ RadialChart.within L 1 = ofRing ρ := by
    have hσ : σ.comp (RadialChart.restrictRing L 1) = ρ :=
      by
        apply RingHom.ext
        intro u
        exact IsLocalization.Away.lift_eq (S:=RadialChart.RingOf L 1)
          (g:=ρ) (RadialChart.filterPoly L 1) hMaskUnit u
    exact (RulingPoint.compose (RadialChart.restrictRing L 1) σ).trans
      (congrArg (fun f : Polys R →+* R => ofRing f) hσ)
  let z₀ := b ≫ RadialChart.entry d L 1
  have hGround : z₀ ≫ BlowCenter.family W = 𝟙 (SpecOf R) := by
    change (b ≫ RadialChart.entry d L 1) ≫ BlowCenter.family W = _
    rw [Category.assoc,RadialChart.entry_family,← Category.assoc,hWithin,Copies.projection]
    change ofRing ρ ≫ ofRing (algebraMap R (Polys R)) = _
    have hId : ρ.comp (algebraMap R (Polys R)) = RingHom.id R :=
      RingHom.ext (fun u => MvPolynomial.eval_C u)
    rw [RulingPoint.compose,hId]
    change Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
    rw [CommRingCat.ofHom_id,Spec.map_id]
  let C := ModifiedCentre.initial a h d L 1
  have hA : PowerSeries.constantCoeff (ρ (T.first 1).base) =
      MvPolynomial.eval 0 (residualBase (T.first 1)) := map_value hRed _
  have hUnit : IsUnit (ρ (T.first 1).base) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (hA.symm ▸ first_off V))
  have hMem : (T.first 1).base ∈ ModifiedChart.baseCentre (T.first 1) := by
    unfold ModifiedChart.baseCentre SeamFlat.pairIdeal
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hIdeal : (ModifiedChart.baseCentre (T.first 1)).map ρ = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem ρ hMem) hUnit
  have hCenter : (alphaActualSecondCenter V t).comap z₀ = ⊤ := by
    change (alphaActualSecondCenter V t).comap (b ≫ RadialChart.entry d L 1) = ⊤
    rw [comap_comp,C.centre,← comap_comp,hWithin,BlowCenter.pull_spec,hIdeal]
    have he : (⊤ : Ideal R) = Ideal.span ({1} : Set R) :=
      (Ideal.span_singleton_eq_top.mpr isUnit_one).symm
    rw [he]
    exact ModifiedCentre.unit_ideal (isUnit_one : IsUnit (1 : R))
  have hFirstZero : ρ (whole (T.first 1)) = 0 := NodeLocal.over_zero c.fast
  have hSlowZero : ρ (whole (V.slow.first 1)) = 0 := NodeLocal.over_zero c.slow
  have hFast : (fastIdeal V W).comap z₀ = ⊥ := by
    change (fastIdeal V W).comap (b ≫ RadialChart.entry d L 1) = ⊥
    rw [comap_comp,C.fast,← comap_comp,hWithin,Hypersurface.pull]
    exact (RulingPoint.principal_bot _).mpr hFirstZero
  have hSlow : (slowIdeal V W).comap z₀ = ⊥ := by
    change (slowIdeal V W).comap (b ≫ RadialChart.entry d L 1) = ⊥
    rw [comap_comp,C.slow,← comap_comp,hWithin,Hypersurface.pull]
    exact (RulingPoint.principal_bot _).mpr hSlowZero
  have hAvoid (x : SpecOf R) : z₀ x ∉ (alphaActualSecondCenter V t).support :=
    by
      change x ∈ z₀ ⁻¹ᵁ (alphaActualSecondCenter V t).support.compl
      rw [(comap_eq_top_iff _ _).mp hCenter]
      trivial
  obtain ⟨z,B⟩ := ModifiedFamily.away (alphaActualSecondCenter V t) z₀ hAvoid
  have hLift : z ≫ alphaActualSecondProjection V t = z₀ :=
    B.w.symm.trans (Category.id_comp _)
  have hE : (alphaActualSecondExceptionalIdeal V t).comap z = ⊤ := by
    change ((alphaActualSecondCenter V t).comap (alphaActualSecondProjection V t)).comap z = ⊤
    rw [← comap_comp,hLift]
    exact hCenter
  have hEOne : (alphaActualSecondExceptionalIdeal V t).comap z = 1 := hE.trans one_eq_top.symm
  obtain ⟨hF,hS⟩ := ModifiedCentre.totals a h
  have hF' := congrArg (fun I : (AlphaActualSecond V t).IdealSheafData => I.comap z) hF
  rw [← comap_comp,hLift,hFast,comap_mul,comap_pow,hEOne,one_pow,one_mul] at hF'
  have hS' := congrArg (fun I : (AlphaActualSecond V t).IdealSheafData => I.comap z) hS
  rw [← comap_comp,hLift,hSlow,comap_mul,hEOne,one_mul] at hS'
  refine ⟨L,b,z,hWithin,hLift,?_,hE,hF'.symm,hS'.symm,?_⟩
  · rw [← Category.assoc,hLift,hGround]
  intro k
  change genericMap K ((ρ.comp (radial (W 0) 1)) (X k)) = P k
  rw [hρ,eval_X,c.original]
  have hk0 : genericMap K (W 0 k) = EPIOneMarkedRees.markCoordinate (v 0) k :=
    congrFun (a.family.changes.marks 0).2 k
  by_cases hk : k = 1
  · simp only [w,PlaneBlowup.source,Function.comp_apply,map_add,map_mul,hk0,PlaneBlowup.ray,ite_eq_left hk,map_one]
  · simp only [w,PlaneBlowup.source,Function.comp_apply,map_add,map_mul,hk0,PlaneBlowup.ray,ite_eq_right hk]

end
end EPI.Incidence.Coble.CenterMeet
