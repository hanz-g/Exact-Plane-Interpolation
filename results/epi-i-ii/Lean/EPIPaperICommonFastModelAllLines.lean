import EPIPaperICommonApplicationGeometricMarkedFibre
import EPIPaperIActualOriginalSwiftScalarBundle
import EPINativeOriginalSwiftModelConormal
import EPIPaperICommonApplicationAuxiliaryRankRows

/-! I, §7.1. Use the same geometric fibre comparison to read every scalar twist, the prescribed conormal and the mark on the actual fast family. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]

section
/-! I, §7.1. A fixed comparison on the actual surface identifies the scalar line for every nonnegative class. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}





omit [IsAlgClosed K] in
theorem scalar {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (o : FiberEquation.Over W (genericMap K) (coordsOf v) b)
    (p : l ≫ alphaActualSecondProjection V t = b)
    {q : A.C.ideal.subscheme ⟶ (swiftStrict V t).subscheme}
    (r : A.C.ideal.subschemeι ≫ l = q ≫ (swiftStrict V t).subschemeι)
    (D : Div) (u : Nonnegative D) :
    Nonempty ((Scheme.Modules.pullback q).obj (actualOriginalSwiftScalarBundle a t D).obj ≅
      (A.fastOn D).obj) := by
  have g : LineBundleClass.pullback l (mk (actualFastScalarRelativeLine a t D)) =
      mk (markedLine (separate A.i) D) := by
    rw [actual_fast_scalar_relative_mk,Lattice.marked_class A.i,← Lattice.signed_of_nonneg A.i u]
    exact vertical_generic a h A.i o p D _
  have y := line_restriction_square r (mk (actualFastScalarRelativeLine a t D))
  erw [g,LineBundleClass.pullback_mk (swiftStrict V t).subschemeι,
    LineBundleClass.pullback_mk A.C.ideal.subschemeι,LineBundleClass.pullback_mk q] at y
  exact mk_eq_mk_iff.mp y
end

section
/-! I, §7.1. On the actual regular model of §2 take one generic fibre square for the conormal, mark and all scalar twists. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}





theorem same_arrow (A : MarkedRows v f s) (m : μ ≠ 0)
    (d : ModifiedFamily.Simultaneous a h) :
    ∃ q : A.C.ideal.subscheme ⟶ (swiftStrict V t).subscheme,
      IsPullback q (A.C.ideal.subscheme ↘ Spec (.of (Geometric K))) (baseMap (swiftStrict V t) (diskMap V t)) (PlaneBase.ofRing (genericMap K)) ∧
      Nonempty ((Scheme.Modules.pullback q).obj (actual_swift_model_conormal a h).obj ≅
        (conormalBundle A.C.cartier).obj) ∧
      ((gentleStrict V t).comap (swiftStrict V t).subschemeι).comap q = A.markAtThree ∧
      ∀ D : Div, Nonnegative D →
        Nonempty ((Scheme.Modules.pullback q).obj (actualOriginalSwiftScalarBundle a t D).obj ≅
          (A.fastOn D).obj) := by
  obtain ⟨g,o,p,r⟩ := a.geometric.comparison
  have z := ModifiedFamily.avoids V h o
  obtain ⟨l,b⟩ := ModifiedFamily.away _ g z
  have y : l ≫ alphaActualSecondProjection V t = g := b.w.symm.trans (Category.id_comp _)
  obtain ⟨_,c⟩ := ModifiedFamily.cartesian _ b z p
  obtain ⟨_,k⟩ := ModifiedFamily.cartesian _ b z r
  have := d.fast.closed
  have := d.slow.closed
  have ef : (swiftStrict V t).comap l = A.C.ideal := by
    have v₀ := ker_eq_comap_of_isPullback
      (ModifiedFamily.modified (alphaActualSecondCenter V t) (RelativeCurve.fastIdeal V W)) c
    change (ModifiedFamily.modified (alphaActualSecondCenter V t)
      (RelativeCurve.fastIdeal V W)).ker.comap l = _
    rw [← v₀,ker_subschemeι,A.curveF]
  have es : (gentleStrict V t).comap l = A.G.ideal := by
    have v₀ := ker_eq_comap_of_isPullback
      (ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W)) k
    change (ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W)).ker.comap l = _
    rw [← v₀,ker_subschemeι,SmoothFiber.scale_curve v m,A.curveS]
  obtain ⟨q,hq⟩ := ModifiedFamily.closed_over ef
  have base : IsPullback l (family (coordsOf v)) (diskMap V t) (PlaneBase.ofRing (genericMap K)) := by
    simpa only [Category.id_comp] using b.flip.paste_vert o.square
  refine ⟨q,hq.flip.paste_vert base,
    conormal_restriction_square (actual_swift_strict_cartier a h) A.C.cartier ef hq.w,
    ?_,fun D => scalar a h o y hq.w D⟩
  exact (comap_comp (gentleStrict V t) q (swiftStrict V t).subschemeι).symm.trans
    ((congrArg (fun u => (gentleStrict V t).comap u) hq.w.symm).trans
      ((comap_comp (gentleStrict V t) A.C.ideal.subschemeι l).trans
        (congrArg (fun J => J.comap A.C.ideal.subschemeι) es)))
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
