import EPIPaperICommonApplicationUniformOnOriginalGerm
import EPIPaperICommonEffectiveOld093

/-! I, §10.1. Actual transport on the two components constructs the normalized labelled model for every nonnegative divisor input. -/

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
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)

variable {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
open Lift
variable {Icut : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Elliptic (oldClass adjusted_data)

section
/-! The residual line extends over the two components for every signed exponent. -/
include data m in
theorem zero_extension (u : A.OverMarks a L.q) (p : Nonnegative D) :
    L.ExtendsAs o g (verticalOnCurve a t (D + (EPI.Mixed.numbers D).x • fast)
      (Kdot (D + (EPI.Mixed.numbers D).x • fast)) * LineBundleClass.mk (actualOriginalGentleConormalBundle a h)) (A.zeroResidual D) := by
  obtain ⟨k,k₀',k₁'⟩ := conormal_extension o g L data m
  refine ⟨?_,?_,?_⟩
  · rw [LineBundleClass.pullback_mul,u (D + (EPI.Mixed.numbers D).x • fast)
      (Kdot (D + (EPI.Mixed.numbers D).x • fast)),k]
    exact A.zero_residual_picard p
  · rw [old_degree_mul,corrected_old_degree,residual_self_pair,k₀',zero_add]
  · rw [bridge_degree_mul,(balanced_iff o g data m (D + (EPI.Mixed.numbers D).x • fast) _).mpr rfl,k₁',zero_add]

include data m in
theorem zero_residual_mark (u : A.OverMarks a L.q) (p : Nonnegative D) :
    ∃ z : A.ZeroAuxiliary D, Nonempty (TwoGonMark o g L
      (verticalOnCurve a t (D + (EPI.Mixed.numbers D).x • fast)
      (Kdot (D + (EPI.Mixed.numbers D).x • fast)) * LineBundleClass.mk (actualOriginalGentleConormalBundle a h)) z.r) := by
  obtain ⟨w,n,r,y,j⟩ := mark_from_class o g L data
    (zero_extension o g L data m u p) (A.zero_residual_degree p)
  exact ⟨⟨w,n,r,y⟩,j⟩
end

section
/-! The same two vertical class readings supply all normalized jets. -/
variable {P : RationalSection (Geometric K) (traceIdeal A.G A.C.ideal)}
    {Q : A.ZeroAuxiliary D}
    (p₀ : TwoGonMark o g L (verticalOnCurve a t fast (Kdot fast)) P)
    (q₀ : TwoGonMark o g L (verticalOnCurve a t (D + (EPI.Mixed.numbers D).x • fast)
      (Kdot (D + (EPI.Mixed.numbers D).x • fast)) * LineBundleClass.mk (actualOriginalGentleConormalBundle a h)) Q.r)
open EPI.Elliptic.MarkedCubic
variable {I₀ : A.G.ideal.subscheme.IdealSheafData}
    {z₀ : RationalSection (Geometric K) (Z:=A.G.ideal.subscheme) I₀}
    (o₀ : TwoGonMark o g L
      (LineBundleClass.mk (actualOriginalGentleConormalBundle a h)) z₀)

include data m p₀ q₀ in
theorem zero_from_vertical (cmp : A.OverMarks a L.q) (prim : L.Primitive)
    (pos : Nonnegative D) {d : A.zeroFrames D} (w : d.Simple) (cert : o₀.point = L.O)
    (rule : ∀ B : Div, (oldClass B).2 0 = 0 → ReadsVertical o g data B) :
    A.FixedZero D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  have left := o₀.matches_of_vertical data p₀ (origin_over_trace o g L data cmp m)
    (rule _ pole_degrees.2.2.1)
  have right := q₀.matches_of_vertical data o₀ (residual_over_origin (a:=a) (t:=t) (h:=h) (D:=D))
    (rule _ (adjusted_data D).2.1)
  obtain ⟨_,hd,_,_,_,c,_,read⟩ := o₀.actual_old_jets data m prim cert
  have z := o₀.origin_frame c read cert
  have keep (b : Bool → K) : ∃ r : Kˣ, ∀ i, b i = r.val * b i :=
    ⟨1,fun _ => (one_mul _).symm⟩
  exact L.zero_model c P Q.r pos w e p₀.linear_zero q₀.linear_zero
    (CompatibleEnds.congr_rows left z (keep _)) (CompatibleEnds.congr_rows right (keep _) z)
    (p₀.pole_specialization c read) (q₀.pole_specialization c read) Q.nz Q.zero

include data m in
theorem zero_of_original_criterion (cmp : A.OverMarks a L.q) (prim : L.Primitive)
    (pos : Nonnegative D)
    (rule : ∀ B : Div, (oldClass B).2 0 = 0 → ReadsVertical o g data B) :
    A.FixedZero D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  obtain ⟨d,w⟩ := A.zero_atlas D
  obtain ⟨_,⟨p₀⟩⟩ := mark_trace o g L data m cmp
  obtain ⟨_,⟨q₀⟩⟩ := zero_residual_mark o g L data m cmp pos
  obtain ⟨_,_,_,o₀,cert⟩ := L.origin_marked o g data m
  exact zero_from_vertical o g L data m p₀ q₀ o₀ cmp prim pos w cert rule
end

section
/-! The actual full pair supplies the normalized model for every effective D. -/
open AlgebraicGerm
variable {P : Fin 2 → Geometric K}

theorem MarkedRows.zero_on_full_pair (A : MarkedRows v f s)
    (n : μ ≠ 0) (w : FullPair (μ:=μ) (s:=s) P V W) :
    ∀ D : EPI.Incidence.Coble.Div, Nonnegative D →
      A.FixedZero D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  obtain ⟨atlas,c,_,r,a,t,h,d,_,i,_,m₀,_,_,p,_,_,o,m,ψ,θ,g,_,data⟩ := w
  have z := CurveEuler.euler_unscaled o d n rfl r g
  obtain ⟨L,q,b⟩ := A.original_primitive o m g n d p.pair i m₀.slow z.2 data
  have rule := vertical_on_family o g L data m q atlas c
  exact fun _ pos => zero_of_original_criterion o g L data m q b pos rule
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
