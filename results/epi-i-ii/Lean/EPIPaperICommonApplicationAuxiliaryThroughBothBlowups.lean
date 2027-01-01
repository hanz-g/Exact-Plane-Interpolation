import EPIPaperICommonApplicationComparisonOnMarkedEnds

/-! On the actual family a single quadratic for a single auxiliary bridge controls all nine reflected marks -/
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

local notation "old" => actualOriginalGentleOldComponent o
attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "iY" => Scheme.IdealSheafData.subschemeι (gentleStrict V t)
local notation "J₆" => EPI.Incidence.Coble.J
local notation "iC" => Scheme.IdealSheafData.subschemeι (FiberEquation.center V)
local notation "d₀" => SpecialUnion.direction (FiberEquation.Over.apart h) 0
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor




variable {U : (gentleStrict V t).subscheme.Opens}

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.FirstNormalNativeLine
local notation "endB" => actualOriginalPairZeroBinaryEndpoint K e
variable (normalIso : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hn : ∀ i : Bool, actualOriginalPairZeroBinaryEndpoint K e i ≫ normalIso.inv =
      OldNodes.slow V (FiberEquation.Over.apart h) i)
    (hν : (normalIso.inv ≫ (FiberEquation.center V).subschemeι) ≫
      BlowCenter.down (specialList e) = actualOriginalMarkedSexticToPlane K e)
local notation "Qv" => actualOriginalNativeFinitePairEndpointValue K e
local notation "I₁" => ExceptionalWeight.point W
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
local notation "T₀" => (normalizedEnds o g normalIso data hn)
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
variable (hg : normalIso.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
open TauCeti.AlgebraicGeometry (projectiveLine)
open MonoidalCategory
open BridgeComparison
local notation "J₂" => alphaActualSecondCenter V t
local notation "L₁" => actualRelativeMarkedWholeLine d₁
local notation "P₂" => alphaActualSecondProjection V t
local notation "Σ₀" => (TwoEnds.post T₀ iY)

local notation "Pᵢ" => (fun j : Fin 9 => Scheme.IdealSheafData.comap (I₁ (indexOf j)) P₂)
open EPI.Elliptic (oldClass)
local notation "Hᵢ" => (fun i : Ten => oldClass (oldIdealAt i))
local notation "e₂" => (alpha_actual_second_exceptional_cartier (V:=V) (t:=t))

local notation "th₀" => (normalIso.inv ≫ iC)
local notation "aH" => (fun i : Fin 9 => Hᵢ (indexOf i))
local notation "IM" => (fun i : Fin 9 => atom_cartier (a:=a) (h:=h) i)
local notation "axis" => actualOriginalPairZeroEndpointAxis
local notation "σ₁" => (fun j : Fin 11 => normalIso.inv ≫ ψ j)
local notation "Q₀" => bridgeValue e
open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
include g in
theorem over_fast_bridge (j : Fin 11) :
    th₀ ≫ t = σ₁ j ≫ P₂ := by
  rw [Category.assoc normalIso.inv iC,Category.assoc normalIso.inv (ψ j),g.swift.above]

include o g data hn in
theorem ends_at_closed (b : Bool) :
    ((Σ₀).first b ≫ (Σ₀).left) ≫ diskMap V t = k₀ := by
  change (N₀ b ≫ old ≫ iY) ≫ diskMap V t = k₀
  rw [Category.assoc,Category.assoc]
  exact both_ends_closed o g data b

include o g data hn hν hg in
theorem atom_by_auxiliary (m : OldNodes.Marking o) (i : Fin 9) (j : Fin 11)
    (F : BinaryForm K 2) (w : BinaryFrame.Presents (σ₁ j) (oldIdeal a h) (binaryCut F))
    (read : ∀ b, observed (endB b) (endpoint_patch e b) (binaryCut F)
      (inverseAxis (axis b) 2) = Q₀ b) :
    (Σ₀).Transport (verticalClass a t (aH i) (Kdot (aH i))) (Q₀)⁻¹ (fun b => Qv b i)⁻¹ := by
  have := alpha_actual_old_fibre_closed h
  obtain ⟨U⟩ := source_picard_line a h
  obtain ⟨d,⟨fr⟩⟩ := first_time_frame a h
  rw [atom_class a (indexOf i) (IM i)]
  refine transport_from_cuts (D:=Σ₀) (m:=d₀) (I:=Pᵢ i)
    (alpha_actual_old_lift_over_first a h).symm J₂ (L₁ (-J₆)) U
    (Scheme.Hom.le_ker_comp iC t) fr (over_fast_bridge g normalIso j) e₂
    (alpha_actual_second_center_comap_cartier a h) d (first_cartier_pull a h d)
    (first_time_product a h) (over_marked_bridge g normalIso)
    (actual_original_gentle_old_component_fac o) (bridge_base_meeting o g normalIso hn)
    (diskMap V t) (ends_at_closed o g data normalIso hn) (binary_ground_field K)
    (IM i) (balanced_atom o g data normalIso hn hg m i) (atom_misses o i)
    (present_lifted_pair g normalIso hν i) w ?_
    (fun b => pair_value_ne e b i) (bridge_value_ne e)
  exact fun b => ⟨_,endpoint_patch e b,inverseAxis (axis b) 2,read_mark_quadratic e b i,read b⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
