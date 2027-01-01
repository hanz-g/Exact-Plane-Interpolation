import EPIPaperICommonApplicationBalancedTwoQuotients
import EPIPaperICommonApplicationTwoOriginalTests

/-! The pole origin is the geometric zero of any nonvanishing global section of the degree-one conormal. -/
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
local notation "π₀" => baseMap (gentleStrict V t) (diskMap V t)
local notation "M₀" => actualOriginalGentleConormalBundle a h
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
local notation "κ" => Geometric K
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
local notation "γη" => Spec.map (CommRingCat.ofHom (genericScalars K (Geometric K)))
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
variable {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    {q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme}
open Lift
variable {J : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
variable (cmp : A.OverMarks a L.q)

local notation "E₀" => conormalBundle A.G.cartier
include data in
theorem MarkedRows.RelativePole.origin_generic
    {w : Γ((conormalBundle A.G.cartier).obj,⊤)} (n : w ≠ 0)
    (r : RationalSection κ ((conormalBundle A.G.cartier).zeroIdealSheaf w)) :
    r.x ≫ L.q = γη ≫ L.O := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : IsProper π₀ := data.family.proper
  have d := line_rank r.base A.genusS E₀ A.trace_degrees.1 (by decide)
  have u : Module.finrank κ Γ((conormalBundle A.G.cartier).obj,⊤) = 1 := by omega
  have nz : pullVia L.q L.iso L.z ≠ 0 := fun h => L.nz
    ((ConcreteCategory.bijective_of_isIso (L.iso.hom.app ⊤)).injective
      (h.trans (map_zero (L.iso.hom.app ⊤).hom).symm))
  apply mark_over_section L.overBase L.divisor L.square.w r.base
  rw [← transported_cut (M:=M₀) (E:=E₀) L.q L.iso L.z,SectionCurve.rigid E₀ u nz n]
  exact r.cut.le

end
end EPI.Incidence.Coble.TwoWeights.Applications
