import EPIPaperIActualOriginalMarkedCrossingPhysicalSection
import EPIPaperIThicknessApply
import EPIPaperISeamPartition
import EPIPaperIOldComponents
import EPIPaperIModifiedDisjointOld

/-! The retained original moving crossing specializes to the actual common swift line. Derive this from the original central product and both original strict ideals, because the same integral crossing avoids the second exceptional divisor. Retain the original radial section, qF and qS; no extra selected point. -/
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

open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftPiece parametrization)
open EPI.Incidence.Coble.Thickness (diskMap)
open EPI.Incidence.Coble.ModifiedCentre (Old)
open EPI.Incidence.Coble.ExceptionalWeight

theorem actual_original_crossing_residue_in_common_swift_line
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    (o : Old a h)
    (z : SpecOf (PowerSeries K) ⟶ AlphaActualSecond V t)
    (hGround : z ≫ diskMap V t = 𝟙 _)
    (hE : (alphaActualSecondExceptionalIdeal V t).comap z = ⊤)
    (hF : (swiftStrict V t).comap z = ⊥)
    (hS : (gentleStrict V t).comap z = ⊥) :
    ∃ p : SpecOf K ⟶ ProjCoordinates.space K 1,
      p ≫ swiftPiece a h (OldNodes.position none) =
        ofRing (PowerSeries.constantCoeff (R:=K)) ≫ z := by
  let c₀ : SpecOf K ⟶ SpecOf (PowerSeries K) :=
    ofRing (PowerSeries.constantCoeff (R:=K))
  let y := c₀ ≫ z
  have hy : y ≫ diskMap V t = c₀ := by
    change (c₀ ≫ z) ≫ diskMap V t = c₀
    rw [Category.assoc,hGround,Category.comp_id]
  have hE' : (alphaActualSecondExceptionalIdeal V t).comap y = ⊤ := by
    change (alphaActualSecondExceptionalIdeal V t).comap (c₀ ≫ z) = ⊤
    rw [comap_comp,hE,comap_top]
  have hF' : (swiftStrict V t).comap y = ⊥ := by
    change (swiftStrict V t).comap (c₀ ≫ z) = ⊥
    rw [comap_comp,hF,comap_bot]
  have hS' : (gentleStrict V t).comap y = ⊥ := by
    change (gentleStrict V t).comap (c₀ ≫ z) = ⊥
    rw [comap_comp,hS,comap_bot]
  have hp₀ : (principal (PowerSeries.X : PowerSeries K)).comap c₀ = ⊥ := by
    change (principal (PowerSeries.X : PowerSeries K)).comap
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) = ⊥
    rw [Hypersurface.pull]
    exact (RulingPoint.principal_bot _).mpr PowerSeries.constantCoeff_X
  have hOld : (oldIdeal a h).comap y = ⊥ := by
    have he := congrArg (fun I : (AlphaActualSecond V t).IdealSheafData => I.comap y)
      (Thickness.total_time a h)
    rw [← comap_comp,hy,hp₀,comap_mul,hE',← one_eq_top,mul_one] at he
    exact he.symm
  let qO := alphaActualSecondOldLift a h
  let : IsClosedImmersion qO := alpha_actual_old_lift_closed a h
  have hkO : qO.ker ≤ y.ker :=
    (le_ker_iff_comap_eq_bot _ _).mpr hOld
  let u := IsClosedImmersion.lift qO y hkO
  have hu : u ≫ qO = y := IsClosedImmersion.lift_fac _ _ _
  have hsOld : (ExceptionalWeight.point (specialList e) 0).comap u = ⊥ := by
    calc
      _ = ((gentleStrict V t).comap qO).comap u :=
        congrArg (fun I : (central e).IdealSheafData => I.comap u) o.2.symm
      _ = ⊥ := by rw [← comap_comp,hu,hS']
  have hOther (j : Ten) (hj : j ≠ 0) :
      (ExceptionalWeight.point (specialList e) j).comap u = ⊤ := by
    have he := congrArg (fun I : (central e).IdealSheafData => I.comap u)
      (ModifiedCentre.disjoint_points h.apart (j:=0) (k:=j) (Ne.symm hj))
    rw [comap_sup,hsOld,bot_sup_eq,comap_top] at he
    exact he
  have hRem : (remaining e).comap u = 1 := by
    rw [remaining,comap_prod]
    exact Finset.prod_eq_one (fun j hj =>
      (hOther j (Finset.mem_erase.mp hj).1).trans one_eq_top.symm)
  have hLine : (oldLine e).comap u = ⊥ := by
    have he := congrArg (fun I : (central e).IdealSheafData => I.comap u) o.1
    change ((swiftStrict V t).comap qO).comap u =
      (oldLine e * remaining e).comap u at he
    rw [← comap_comp,hu,hF',comap_mul,hRem,mul_one] at he
    exact he.symm
  let l := StrictLine.lifted h.apart
  let : IsClosedImmersion l := StrictLine.lifted_closed h.apart
  have hkL : l.ker ≤ u.ker := by
    rw [show l.ker = oldLine e from StrictLine.lifted_kernel h.apart]
    exact (le_ker_iff_comap_eq_bot _ _).mpr hLine
  let p := IsClosedImmersion.lift l u hkL
  have hp : p ≫ l = u := IsClosedImmersion.lift_fac _ _ _
  refine ⟨p,?_⟩
  rw [OldNodes.at_first]
  change p ≫ (parametrization h.apart 0 ≫ qO) = y
  have hPar : parametrization h.apart 0 = l := ite_eq_left rfl
  rw [hPar,← Category.assoc,hp,hu]

theorem actual_original_marked_crossing_both_sections_and_residue_line
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (o : Old a h) (c : Through V P r) :
    ∃ (L : ProjectiveMarks.Window W 0)
      (b : SpecOf (PowerSeries K) ⟶ SpecOf (RadialChart.RingOf L 1))
      (z : SpecOf (PowerSeries K) ⟶ AlphaActualSecond V t)
      (qF : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme)
      (qS : SpecOf (PowerSeries K) ⟶ (gentleStrict V t).subscheme)
      (p : SpecOf K ⟶ ProjCoordinates.space K 1),
      b ≫ RadialChart.within L 1 = ofRing (MvPolynomial.eval r.1) ∧
      z ≫ alphaActualSecondProjection V t =
        b ≫ RadialChart.entry (ProjectiveMarks.lifted a.family.changes) L 1 ∧
      z ≫ diskMap V t = 𝟙 _ ∧
      (alphaActualSecondExceptionalIdeal V t).comap z = ⊤ ∧
      (swiftStrict V t).comap z = ⊥ ∧ (gentleStrict V t).comap z = ⊥ ∧
      qF ≫ (swiftStrict V t).subschemeι = z ∧
      qS ≫ (gentleStrict V t).subschemeι = z ∧
      p ≫ swiftPiece a h (OldNodes.position none) =
        ofRing (PowerSeries.constantCoeff (R:=K)) ≫ z ∧
      (∀ k, genericMap K (MvPolynomial.eval r.1 (radial (W 0) 1 (X k))) = P k) := by
  obtain ⟨L,b,z,hB,hZ,hT,hE,hF,hS,hP⟩ := actual_original_marked_crossing_physical_section a h c
  let qF := IsClosedImmersion.lift (swiftStrict V t).subschemeι z
    ((swiftStrict V t).ker_subschemeι.trans_le ((le_ker_iff_comap_eq_bot _ _).mpr hF))
  let qS := IsClosedImmersion.lift (gentleStrict V t).subschemeι z
    ((gentleStrict V t).ker_subschemeι.trans_le ((le_ker_iff_comap_eq_bot _ _).mpr hS))
  obtain ⟨p,hp⟩ := actual_original_crossing_residue_in_common_swift_line o z hT hE hF hS
  exact ⟨L,b,z,qF,qS,p,hB,hZ,hT,hE,hF,hS,
    IsClosedImmersion.lift_fac _ _ _,IsClosedImmersion.lift_fac _ _ _,hp,hP⟩

end
end EPI.Incidence.Coble.CenterMeet
