import EPIPaperIActualFastScalarRelativeLineClass
import EPIPaperIModifiedGeneric
import EPIPaperICommonLatticeDegree

/-! The original fast scalar line on the very same generic member of the second modification.
Use the vertical_generic class comparison and the actual geometric Cartesian square. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Hartogs
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}


omit [IsAlgClosed K] in
theorem actual_fast_scalar_relative_generic
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Function.Injective v) (D : Div) :
    ∃ (g : Surface (coordsOf v) ⟶ Surface W)
      (_o : FiberEquation.Over W (genericMap K) (coordsOf v) g)
      (l : Surface (coordsOf v) ⟶ AlphaActualSecond V t),
      l ≫ alphaActualSecondProjection V t = g ∧
      IsPullback l (family (coordsOf v))
        (alphaActualSecondProjection V t ≫ family W) (PlaneBase.ofRing (genericMap K)) ∧
      LineBundleClass.pullback l (mk (actualFastScalarRelativeLine a t D)) =
        Lattice.signed i D ∧
      ∃ q, IsPullback (curve v 67 f).subschemeι q l
          (ModifiedFamily.modified (alphaActualSecondCenter V t) (RelativeCurve.fastIdeal V W)) ∧
        Nonempty (((Scheme.Modules.pullback (q ≫
          ModifiedFamily.modified (alphaActualSecondCenter V t) (RelativeCurve.fastIdeal V W))).obj
            (actualFastScalarRelativeLine a t D).obj) ≅
          (Scheme.Modules.pullback (curve v 67 f).subschemeι).obj (Lattice.whole i D).obj) := by
  obtain ⟨g,o,q,_⟩ := a.geometric.comparison
  have hAvoid := ModifiedFamily.avoids V h o
  obtain ⟨l,b⟩ := ModifiedFamily.away (alphaActualSecondCenter V t) g hAvoid
  have hg : l ≫ alphaActualSecondProjection V t = g :=
    b.w.symm.trans (Category.id_comp _)
  let A : LineBundleClass (AlphaActualSecond V t) := mk (actualFastScalarRelativeLine a t D)
  let I := alphaActualSecondExceptionalIdeal V t
  let hI : I.IsEffectiveCartier :=
    alpha_actual_second_exceptional_cartier (V:=V) (t:=t)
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
  have hMarked : LineBundleClass.pullback g
      (mk (actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D)) =
      Lattice.signed i D :=
    (actual_relative_whole_line_pullback_class (ProjectiveMarks.lifted a.family.changes)
      (genericMap K) g o D).trans (actual_relative_whole_field_class i o.apart D)
  have hL : LineBundleClass.pullback l A = Lattice.signed i D := by
    change LineBundleClass.pullback l (mk (actualFastScalarRelativeLine a t D)) = _
    rw [actual_fast_scalar_relative_mk,LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,hg,
      LineBundleClass.pullback_zpow]
    change LineBundleClass.pullback g
      (mk (actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D)) *
      (LineBundleClass.pullback l (mk hI.toInvertibleSheaf)) ^ Kdot D = _
    rw [hMarked,hE,one_zpow,mul_one]
  obtain ⟨q',w⟩ := ModifiedFamily.cartesian (alphaActualSecondCenter V t) b hAvoid q
  refine ⟨g,o,l,hg,?_,hL,q',w,?_⟩
  · simpa only [Category.id_comp] using b.flip.paste_vert o.square
  let j := (curve v 67 f).subschemeι
  let m := ModifiedFamily.modified (alphaActualSecondCenter V t) (RelativeCurve.fastIdeal V W)
  have hCart : j ≫ l = q' ≫ m := w.w
  have he : LineBundleClass.pullback (q' ≫ m) A =
      LineBundleClass.pullback j (mk (Lattice.whole i D)) := by
    calc
      _ = LineBundleClass.pullback (j ≫ l) A :=
        congrArg (fun k => LineBundleClass.pullback k A) hCart.symm
      _ = LineBundleClass.pullback j (LineBundleClass.pullback l A) :=
        (LineBundleClass.pullback_comp j l A).symm
      _ = _ := congrArg (LineBundleClass.pullback j) (hL.trans (Lattice.whole_class i D).symm)
  change LineBundleClass.pullback (q' ≫ m) (mk (actualFastScalarRelativeLine a t D)) =
    LineBundleClass.pullback j (mk (Lattice.whole i D)) at he
  erw [LineBundleClass.pullback_mk,LineBundleClass.pullback_mk] at he
  exact mk_eq_mk_iff.mp he

end
end EPI.Incidence.Coble.ActualSecondGeometry
