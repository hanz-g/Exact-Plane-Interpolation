import EPIPaperICommonApplicationPrimitiveAtClosedPole

/-! At the actual marked origin the first centred section vanishes and the second generates; the two translations are arbitrary. -/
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
local notation "P₀" => ProjCoordinates.space K 1
local notation "old" => actualOriginalGentleOldComponent o
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    {E : InvertibleSheaf A.G.ideal.subscheme}
    (j : (Scheme.Modules.pullback L.q).obj M.obj ≅ E.obj)
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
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
variable {Icut : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor

local notation "Bnet" => poleNet M₀ L.z L.x L.y


variable (j₃ : ((Scheme.Modules.pullback (actualOriginalGentleOldComponent o)).obj ((actualOriginalGentleConormalBundle a h).objTensorPow 3).obj ≅ (oldTwist K 3).obj))
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)


theorem TwoGonMark.old_values_at_pole (prim : L.Primitive) (cO : C.point = L.O)
    (r s : PowerSeries K) :
    EPI.Elliptic.MarkedCubic.value (L.oldEntry o j₃ 1 r) C.coordinate 1 = 0 ∧
    EPI.Elliptic.MarkedCubic.value (L.oldEntry o j₃ 2 s) C.coordinate 1 ≠ 0 := by
  have : IsProper (P₀ ↘ Spec (.of K)) := ProjCoordinates.proper K 1
  let _ := Disk.curve_proper A.G
  have v := C.closed.trans (congrArg (fun z => k₀ ≫ z) cO)
  have u := C.geometric.trans (congrArg (fun z => γη ≫ z) cO)
  obtain ⟨B,b⟩ := trait_unit_frame L.O ((M₀).objTensorPow 3) L.y prim.yUnit
  have k := OnTrait.at_infinity L.q M₀ L.z L.x L.y (genericScalars K κ)
    L.O r₀ u B genericScalars_injective
    (by rw [u];exact L.hz) (by rw [u];exact L.hx) (by rw [u];exact L.hy)
  have y : B.read (Bnet 2) = 1 := b
  obtain ⟨d,hd,q₁,q₂⟩ := centred_trace_values old L.O C.onOld v j₃ π₀ L.overBase
    Bnet r s (L.old_net_reads o j₃ r s C.onOld C.coordinate C.cut) B
  rw [k.1,k.2,mul_zero,sub_zero,map_zero] at q₁
  rw [k.1,y,mul_zero,sub_zero,map_one] at q₂
  refine ⟨(mul_eq_zero.mp q₁.symm).resolve_left hd,fun hn => ?_⟩
  exact one_ne_zero (q₂.trans (by rw [hn,mul_zero]))

end
end EPI.Incidence.Coble.TwoWeights.Applications
