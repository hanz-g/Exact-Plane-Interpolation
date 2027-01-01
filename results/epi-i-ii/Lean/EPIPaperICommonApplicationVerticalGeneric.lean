import EPIPaperICommonApplicationMarksOverRing

/-! Every signed vertical correction is invisible on the same geometric generic lift. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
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
open ActualSecondGeometry
open SectionCurve (SamePair)
open Thickness (SmoothingData)
open SpecialUnion (oldIdeal gentleJoin)
open BinaryFrame
attribute [local instance] overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] EPI.Incidence.Coble.Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : BlowBase.central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
open Branch
open SpecialUnion (gentlePiece)
open ModifiedCentre (seam)
open OldNodes (star)
attribute [local instance] CurveEuler.groundOver
variable (o : Old a h) (g : Diagram a h ψ θ)
    (M : InvertibleSheaf (gentleStrict V t).subscheme) {z : Γ(M.obj,⊤)}
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    {E : InvertibleSheaf A.G.ideal.subscheme}
    (j : (Scheme.Modules.pullback L.q).obj M.obj ≅ E.obj)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "pr₂" => alphaActualSecondProjection V t
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
variable {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    {q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme}

omit [IsAlgClosed K] in
theorem vertical_generic (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Function.Injective v)
    (o : FiberEquation.Over W (genericMap K) (coordsOf v) b)
    (p : l ≫ pr₂ = b) (D : Div) (n : ℤ) :
    LineBundleClass.pullback l (verticalClass a t D n) = Lattice.signed i D := by
  let I := alphaActualSecondExceptionalIdeal V t
  let hI : I.IsEffectiveCartier := alpha_actual_second_exceptional_cartier
  have hAvoid := ModifiedFamily.avoids V h o
  have hUnit : I.comap l = ⊤ := by
    change ((alphaActualSecondCenter V t).comap (alphaActualSecondProjection V t)).comap l = ⊤
    rw [← comap_comp,p]
    exact (comap_eq_top_iff (alphaActualSecondCenter V t) b).mpr
      (top_unique (fun y _ => hAvoid y))
  let hIC : (I.comap l).IsEffectiveCartier := hUnit.symm ▸ isEffectiveCartier_top _
  have hE : LineBundleClass.pullback l (mk hI.toInvertibleSheaf) = 1 :=
    (hI.pullback_mk_toInvertibleSheaf (g:=l) hIC).trans
      ((mk_toInvertibleSheaf_congr hIC (isEffectiveCartier_top _) hUnit).trans
        mk_toInvertibleSheaf_top)
  have hc : LineBundleClass.pullback b
      (mk (actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D)) =
      Lattice.signed i D :=
    (actual_relative_whole_line_pullback_class (ProjectiveMarks.lifted a.family.changes)
      (genericMap K) b o D).trans (actual_relative_whole_field_class i o.apart D)
  rw [verticalClass,LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,p,hc,
    LineBundleClass.pullback_zpow,hE,one_zpow,mul_one]

end
end EPI.Incidence.Coble.TwoWeights.Applications
