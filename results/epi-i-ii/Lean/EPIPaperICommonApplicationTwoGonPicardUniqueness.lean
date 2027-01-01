import EPIPaperICommonApplicationTwoGonMultidegrees

/-! The marked geometric generic class and the two component degrees determine an arbitrary line class on the original total curve. Shift a quotient by the actual conormal and compare two degree-one marks. -/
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
local notation "Y₀" => Scheme.IdealSheafData.subscheme (gentleStrict V t)
local notation "M₀" => actualOriginalGentleConormalBundle a h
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

include data in
theorem two_gon_picard_unique (m : OldNodes.Marking o)
    {C J : LineBundleClass Y₀}
    (generic : LineBundleClass.pullback L.q C = LineBundleClass.pullback L.q J)
    (first : oldDegree o C = oldDegree o J)
    (second : bridgeDegree g C = bridgeDegree g J) : C = J := by
  have c := conormal_extension o g L data m
  let T := C / J * mk M₀
  have t : T * J = C * mk M₀ := by
    rw [show T = C / J * mk M₀ from rfl,mul_right_comm,div_mul_cancel]
  have e : LineBundleClass.pullback L.q (T * J) =
      LineBundleClass.pullback L.q (C * mk M₀) := congrArg _ t
  rw [LineBundleClass.pullback_mul L.q T J,LineBundleClass.pullback_mul L.q C,
    generic,mul_comm (LineBundleClass.pullback L.q T)] at e
  have p := congrArg (oldDegree o) t
  have q := congrArg (bridgeDegree g) t
  rw [old_degree_mul o T J,old_degree_mul o C,first,c.2.1] at p
  rw [bridge_degree_mul g T J,bridge_degree_mul g C,second,c.2.2] at q
  have h : L.ExtendsAs o g T (conormalBundle A.G.cartier) :=
    ⟨(mul_left_cancel e).trans c.1,by omega,by omega⟩
  have u := unique_one_zero_class o g L data A.trace_degrees.1 h c
  rw [u,mul_comm] at t
  exact (mul_right_cancel t).symm

end
end EPI.Incidence.Coble.TwoWeights.Applications
