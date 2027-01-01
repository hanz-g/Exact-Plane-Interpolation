import EPIPaperIActualOldCenterSignedPicardClass
import EPIPaperIActualRelativeMarkedWholeLine
import EPIPaperIModifiedGeneric
import EPIEllipticOldRestriction
import EPIPaperICommonLatticeIsometry
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! The vertical line correction for the actual slow Tate comparison,
on the original second modified total space. Over its actual old surface
it is the marked class adjusted D, and along the very same geometric
generic lift it has the original degree-zero candidate D+xG_f. In
particular the generic slow closed member and its morphism are not
replaced by a different elliptic curve. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.TwoWeights EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.ValuedArc
attribute [local instance 2100] Field.toCommRing
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

def actualTateCorrectedRelativeLine (a : FiberEquation.Complete V W)
    (t : central e ⟶ Surface W) (D : Div) : InvertibleSheaf (AlphaActualSecond V t) :=
  let A := D + (EPI.Mixed.numbers D).x • fast
  let L := actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) A
  let E := (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf
  ((InvertibleSheaf.pullback (alphaActualSecondProjection V t)).obj L).tensorProduct
    (E.tensorZPow (Kdot A))

theorem actual_tate_corrected_relative_old_class
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (D : Div) :
    LineBundleClass.pullback (alphaActualSecondOldLift a h)
      (mk (actualTateCorrectedRelativeLine a t D)) =
      Lattice.signed (sites_injective e) (EPI.Elliptic.adjusted D) := by
  let A := D + (EPI.Mixed.numbers D).x • fast
  let d := ProjectiveMarks.lifted a.family.changes
  let L := actualRelativeMarkedWholeLine d A
  let E := (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf
  let i := sites_injective e
  have hL : LineBundleClass.pullback t (mk L) = Lattice.signed i A :=
    (actual_relative_whole_line_pullback_class d PowerSeries.constantCoeff t h A).trans
      (actual_relative_whole_field_class i h.apart A)
  have hE := actual_second_exceptional_old_signed_picard_class a h
  have hJ : -EPI.Incidence.Coble.J = (2:ℤ) • canonical := by
    rw [marked_J,neg_smul,neg_neg]
  have hPow : (Lattice.signed i (-EPI.Incidence.Coble.J)) ^ Kdot A =
      Lattice.signed i ((2*Kdot A) • canonical) := by
    rw [hJ,← Lattice.signed_scale i (Kdot A),smul_smul,mul_comm (Kdot A) 2]
  change LineBundleClass.pullback (alphaActualSecondOldLift a h)
    (mk (((InvertibleSheaf.pullback (alphaActualSecondProjection V t)).obj L).tensorProduct
      (E.tensorZPow (Kdot A)))) = _
  rw [mk_tensorProduct,mk_tensorZPow,LineBundleClass.pullback_mul,
    LineBundleClass.pullback_zpow,← LineBundleClass.pullback_mk,LineBundleClass.pullback_comp,
    alpha_actual_old_lift_over_first a h,hL,hE]
  refine Eq.trans (congrArg ((Lattice.signed i A) * ·) hPow) ?_
  exact (Lattice.signed_add i A ((2*Kdot A) • canonical)).symm

theorem actual_tate_corrected_relative_old_iso
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (D : Div) :
    Nonempty (((Scheme.Modules.pullback (alphaActualSecondOldLift a h)).obj
      (actualTateCorrectedRelativeLine a t D).obj) ≅
      (Lattice.whole (sites_injective e) (EPI.Elliptic.adjusted D)).obj) := by
  have he := (actual_tate_corrected_relative_old_class a h D).trans
    (Lattice.whole_class (sites_injective e) (EPI.Elliptic.adjusted D)).symm
  rw [LineBundleClass.pullback_mk] at he
  exact mk_eq_mk_iff.mp he

omit [IsAlgClosed K] in
theorem actual_tate_corrected_relative_generic_slow
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Function.Injective v) (D : Div) :
    let A := D + (EPI.Mixed.numbers D).x • fast
    ∃ (g : Surface (coordsOf v) ⟶ Surface W)
      (_o : FiberEquation.Over W (genericMap K) (coordsOf v) g)
      (l : Surface (coordsOf v) ⟶ AlphaActualSecond V t),
      l ≫ alphaActualSecondProjection V t = g ∧
      IsPullback l (family (coordsOf v))
        (alphaActualSecondProjection V t ≫ family W) (PlaneBase.ofRing (genericMap K)) ∧
      LineBundleClass.pullback l (mk (actualTateCorrectedRelativeLine a t D)) =
        Lattice.signed i A ∧
      ∃ q, IsPullback (curve v 6 s).subschemeι q l
          (ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W)) ∧
        Nonempty (((Scheme.Modules.pullback (q ≫
          ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W))).obj
            (actualTateCorrectedRelativeLine a t D).obj) ≅
          (Scheme.Modules.pullback (curve v 6 s).subschemeι).obj (Lattice.whole i A).obj) := by
  intro A
  obtain ⟨g,o,_,q⟩ := a.geometric.comparison
  have hAvoid := ModifiedFamily.avoids V h o
  obtain ⟨l,b⟩ := ModifiedFamily.away (alphaActualSecondCenter V t) g hAvoid
  have hg : l ≫ alphaActualSecondProjection V t = g :=
    b.w.symm.trans (Category.id_comp _)
  let I := alphaActualSecondExceptionalIdeal V t
  let hI : I.IsEffectiveCartier := alpha_actual_second_exceptional_cartier
  have hUnit : I.comap l = ⊤ := by
    change ((alphaActualSecondCenter V t).comap (alphaActualSecondProjection V t)).comap l = ⊤
    rw [← comap_comp,hg]
    exact (comap_eq_top_iff (alphaActualSecondCenter V t) g).mpr
      (top_unique (fun y _ => hAvoid y))
  let hIC : (I.comap l).IsEffectiveCartier := hUnit.symm ▸ isEffectiveCartier_top _
  have hE : LineBundleClass.pullback l (mk hI.toInvertibleSheaf) = 1 :=
    (hI.pullback_mk_toInvertibleSheaf (g:=l) hIC).trans
      ((mk_toInvertibleSheaf_congr hIC (isEffectiveCartier_top _) hUnit).trans
        mk_toInvertibleSheaf_top)
  let d := ProjectiveMarks.lifted a.family.changes
  let L := actualRelativeMarkedWholeLine d A
  have hG : LineBundleClass.pullback g (mk L) = Lattice.signed i A :=
    (actual_relative_whole_line_pullback_class d (genericMap K) g o A).trans
      (actual_relative_whole_field_class i o.apart A)
  have hL : LineBundleClass.pullback l (mk (actualTateCorrectedRelativeLine a t D)) =
      Lattice.signed i A := by
    change LineBundleClass.pullback l
      (mk (((InvertibleSheaf.pullback (alphaActualSecondProjection V t)).obj L).tensorProduct
        (hI.toInvertibleSheaf.tensorZPow (Kdot A)))) = _
    rw [mk_tensorProduct,mk_tensorZPow,LineBundleClass.pullback_mul,
      LineBundleClass.pullback_zpow,← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp,hg,hG,hE,one_zpow,mul_one]
  obtain ⟨q',w⟩ := ModifiedFamily.cartesian (alphaActualSecondCenter V t) b hAvoid q
  refine ⟨g,o,l,hg,?_,hL,q',w,?_⟩
  · simpa only [Category.id_comp] using b.flip.paste_vert o.square
  have he : LineBundleClass.pullback (q' ≫
      ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W))
      (mk (actualTateCorrectedRelativeLine a t D)) =
      LineBundleClass.pullback (curve v 6 s).subschemeι (mk (Lattice.whole i A)) := by
    rw [← w.w,← LineBundleClass.pullback_comp,hL]
    exact congrArg (LineBundleClass.pullback (curve v 6 s).subschemeι) (Lattice.whole_class i A).symm
  erw [LineBundleClass.pullback_mk,LineBundleClass.pullback_mk] at he
  exact mk_eq_mk_iff.mp he

end
end EPI.Incidence.Coble.ActualSecondGeometry
