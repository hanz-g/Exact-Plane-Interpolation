import EPIPaperICommonApplicationLinearCutEvaluation
import EPIPaperICommonApplicationOriginalTwoEnds
import EPIPaperICommonApplicationOriginalOrderAndMatching

/-! Identify the pulled Cartier ideals from the actual marked trait sections with their normalized binary equations. -/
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



variable {U : (gentleStrict V t).subscheme.Opens}

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Image (vanishAt linear_vanish)
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)
variable {H' : LineBundleClass (gentleStrict V t).subscheme}
    {Icut' : A.G.ideal.subscheme.IdealSheafData}
    {r₁ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut'}
    (C' : TwoGonMark o g L (J:=Icut') H' r₁)

include C in
theorem TwoGonMark.presents :
    Presents old C.point.ker (linearCut (markedDirection e C.coordinate)) := by
  let w := markedDirection e C.coordinate
  have hw : w 1 ≠ 0 := by simp [w,markedDirection,labelledVector,endVector]
  have nw : w ≠ 0 := fun l => hw (congrFun l 1)
  have n : vanishAt w ≠ 0 := by
    intro z
    have p := EPI.Incidence.Image.vanishing w ![1,0]
    exact hw (by simpa [z,wedge] using p.symm)
  obtain ⟨i,h⟩ := actual_original_first_binary_homogeneous_ideal_is_negative_twist K (linear_vanish w) n
  exact Presents.of_eq C.cartier C.cut (SpecialUnion.linear_cartier nw) i h

include C C' data in
theorem TwoGonMark.transport_pair :
    (originalEnds o g data).Transport (H / H')⁻¹ (endpoint C'.form / endpoint C.form) 1 := by
  have t : (originalEnds o g data).Transport
      (LineBundleClass.mk C.cartier.toInvertibleSheaf / LineBundleClass.mk C'.cartier.toInvertibleSheaf)
      (endpoint C'.form / endpoint C.form) 1 := by
    refine TwoEnds.cuts (D:=originalEnds o g data) C.cartier C'.cartier C.disjoint C'.disjoint C.presents C'.presents ?_ C.ends_unit
    intro i
    refine ⟨_,node_patch e i,normalSelector e i,?_,?_⟩
    · rw [C.ends]
      exact read_linear_cut e i _
    · rw [C'.ends]
      exact read_linear_cut e i _
  rw [C.ideal,C'.ideal,inv_div_inv] at t
  rw [inv_div]
  exact t

end
end EPI.Incidence.Coble.TwoWeights.Applications
