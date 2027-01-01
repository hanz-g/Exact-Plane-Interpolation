import EPIPaperICommonApplicationRelativeVerticalClass

/-! The same marked exceptional pair computes every vertical twist on the actual bridge. -/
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
local notation "br" => actualOriginalGentleBridgeComponent g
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
local notation "E₂" => IsEffectiveCartier.toInvertibleSheaf (alpha_actual_second_exceptional_cartier (V:=V) (t:=t))
local notation "s₀" => Lattice.signed (sites_injective e)
local notation "D₀" => actualOldExceptionalIdealClass 0
local notation "iC" => Scheme.IdealSheafData.subschemeι (FiberEquation.center V)
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)

include g data in
theorem vertical_bridge_exceptional (m : OldNodes.Marking o) :
    LineBundleClass.pullback θ (mk E₂) =
      (LineBundleClass.pullback iC (s₀ D₀))⁻¹ := by
  let hE := (ExceptionalWeight.one_component h.apart 0).isEffectiveCartier
  let hQ := actual_slow_pair_trace_cartier o m
  have u : LineBundleClass.pullback iC (mk hE.toInvertibleSheaf) = mk hQ.toInvertibleSheaf :=
    hE.pullback_mk_toInvertibleSheaf hQ
  rw [actual_original_old_exceptional_signed_class h.apart 0] at u
  exact (actual_slow_ruling_second_exceptional_pair_class o m g data.family).trans
    (congrArg Inv.inv u.symm)

include data in
theorem vertical_bridge (m : OldNodes.Marking o) (D : Div) (n : ℤ) :
    LineBundleClass.pullback br (verticalOnCurve a t D n) =
      LineBundleClass.pullback iC (s₀ (D - n • D₀)) := by
  have p : θ ≫ pr₂ = iC ≫ t := g.gentle.2.1
  have j := actual_original_gentle_bridge_component_fac g
  rw [verticalOnCurve,LineBundleClass.pullback_comp,j,verticalClass,
    LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,p,
    ← LineBundleClass.pullback_comp,relative_marked_special a h D,
    LineBundleClass.pullback_zpow,vertical_bridge_exceptional o g data m,
    Lattice.signed_sub,Lattice.signed_scale,div_eq_mul_inv]
  erw [LineBundleClass.pullback_mul iC (s₀ D) ((s₀ D₀ ^ n)⁻¹),
    LineBundleClass.pullback_inv iC (s₀ D₀ ^ n),LineBundleClass.pullback_zpow iC (s₀ D₀) n]
  exact congrArg (LineBundleClass.pullback iC (s₀ D) * ·)
    (inv_zpow (LineBundleClass.pullback iC (s₀ D₀)) n)

end
end EPI.Incidence.Coble.TwoWeights.Applications
