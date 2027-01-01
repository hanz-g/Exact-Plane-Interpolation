import EPIPaperICommonApplicationFirstSurfaceTime
import EPIPaperICommonApplicationSexticPairComparison
import EPIPaperICommonApplicationSexticToCubicOnActualCurve

/-! The marked pair on the normalized component after both blowups -/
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
local notation "br" => actualOriginalGentleBridgeComponent g
attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "iY" => Scheme.IdealSheafData.subschemeι (gentleStrict V t)
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor




variable {U : (gentleStrict V t).subscheme.Opens}

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.FirstNormalNativeLine
variable (normalIso : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hn : ∀ i : Bool, actualOriginalPairZeroBinaryEndpoint K e i ≫ normalIso.inv =
      OldNodes.slow V (FiberEquation.Over.apart h) i)
    (hν : (normalIso.inv ≫ (FiberEquation.center V).subschemeι) ≫
      BlowCenter.down (specialList e) = actualOriginalMarkedSexticToPlane K e)
local notation "I₁" => ExceptionalWeight.point W
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
variable (hg : normalIso.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
open TauCeti.AlgebraicGeometry (projectiveLine)
open MonoidalCategory
open BridgeComparison
local notation "P₂" => alphaActualSecondProjection V t
local notation "Pᵢ" => (fun j : Fin 9 => Scheme.IdealSheafData.comap (I₁ (indexOf j)) P₂)
open EPI.Elliptic (oldClass)
omit [CharZero K] [IsAlgClosed K] in
theorem binary_ground_field (K : Type u) [Field K] : IsField Γ(ProjCoordinates.space K 1,⊤) := by
  have : IsIntegral (ProjCoordinates.space K 1) := proj_integral K 1
  have : IsProper (ProjCoordinates.ground K 1) := ProjCoordinates.proper K 1
  exact isField_of_universallyClosed K (ProjCoordinates.ground K 1)

include a h in
theorem atom_cartier (i : Fin 9) : (Pᵢ i).IsEffectiveCartier :=
  first_cartier_pull a h (ExceptionalWeight.one_component d₁ (indexOf i)).isEffectiveCartier

include hν in
theorem present_lifted_pair (i : Fin 9) :
    BinaryFrame.Presents ((normalIso.inv ≫ br) ≫ iY) (Pᵢ i) (binaryCut (pairForm e i)) := by
  obtain ⟨u,w⟩ := actual_original_first_binary_homogeneous_ideal_is_negative_twist K
    (pair_deg (point e) (indexOf i)) (pair_ne (point e) (indexOf i))
  refine BinaryFrame.Presents.of_eq (atom_cartier (a:=a) (h:=h) i) ?_
    (actual_original_marked_binary_pair_cartier K e (indexOf i)) u w
  change ((I₁ (indexOf i)).comap P₂).comap _ = _
  rw [← comap_comp,Category.assoc _ iY P₂,bridge_pair g normalIso hν]

theorem atom_misses (i : Fin 9) : (Pᵢ i).comap (old ≫ iY) = ⊤ := by
  change ((I₁ (indexOf i)).comap P₂).comap _ = _
  rw [← comap_comp,Category.assoc _ iY P₂,old_misses_other o]

end
end EPI.Incidence.Coble.TwoWeights.Applications
