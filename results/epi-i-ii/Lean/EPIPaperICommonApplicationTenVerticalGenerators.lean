import EPIPaperICommonApplicationSlowFromVertical
import EPIEllipticMarkedCubicIntegralOldBasis
import EPIEllipticMarkedCubicReflectedCharacters

/-! The signed vertical comparison for every old class reduces to one plane and nine labelled ideals, with no bound on the multiplicities. -/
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
local notation "old" => actualOriginalGentleOldComponent o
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
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
variable {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    {q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme}
open Lift
variable {Icut : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor

open EPI.Elliptic (oldClass adjusted_data)
open EPI.Mixed EPI.Elliptic EPI.Directional Filter Topology
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.FirstNormalNativeLine

theorem reads_reflection (B : Div) :
    ReadsVertical o g data (oldClass B) ↔
      (originalEnds o g data).Transport
        (verticalOnCurve a t (oldClass B) (Kdot (oldClass B)))
        (quotientCharacter e B) (planeCharacter e B) := by
  unfold ReadsVertical quotientCharacter planeCharacter
  rw [reflect_twice,reflect_deg]

include m in
theorem ten_vertical_generators (cmp : A.OverMarks a L.q)
    (plane : ReadsVertical o g data (oldClass oldPlane))
    (pairs : ∀ i, ReadsVertical o g data (oldClass (oldIdealAt (indexOf i))))
    (B : Div) (z : (oldClass B).2 0 = 0) :
    ReadsVertical o g data B := by
  let P := fun D => ReadsVertical o g data (oldClass D)
  have sub : ∀ {D F}, P D → P F → P (D-F) := by
    intro D F u v
    have t₀ := ((reads_reflection o g data D).mp u).div ((reads_reflection o g data F).mp v)
    apply (reads_reflection o g data _).mpr
    rw [planeCharacter_sub,quotientCharacter_sub,reflect_sub,balanced_sub o g L data cmp m]
    exact t₀
  have zero : P 0 := by simpa only [sub_self] using (sub (D:=oldPlane) (F:=oldPlane) plane plane)
  have neg {D : Div} (d : P D) : P (-D) := by simpa only [zero_sub] using sub zero d
  let S : AddSubgroup Div :=
    { carrier := {D : Div | P D}
      zero_mem' := zero
      neg_mem' := fun d => neg d
      add_mem' := by
        intro x y d f
        change P (x+y)
        rw [← sub_neg_eq_add]
        exact sub d (neg f) }
  have n : P (oldClass B) := old_basis S plane pairs z
  unfold P at n
  rwa [reflect_twice] at n

end
end EPI.Incidence.Coble.TwoWeights.Applications
