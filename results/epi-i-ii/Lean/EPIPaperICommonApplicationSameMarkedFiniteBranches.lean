import EPIPaperICommonApplicationFastTraceTwoBranches
import EPIPaperICommonApplicationFiniteTangentOnFirstSurface

/-! All eighteen labels on the binary normalization agree with the actual points on the original exceptional lines -/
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
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "iC" => Scheme.IdealSheafData.subschemeι (FiberEquation.center V)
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
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
variable (hg : normalIso.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
open TauCeti.AlgebraicGeometry (projectiveLine)
open MonoidalCategory
open BridgeComparison

open EPI.Elliptic (oldClass)

local notation "σ₁" => (fun j : Fin 11 => normalIso.inv ≫ ψ j)
open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Marked (contact)
open EPI.Incidence.Coble.NormalBase (param)
local notation "older" => OldNodes.older V (FiberEquation.Over.apart h)
open EPI.Incidence.Coble.FastContacts (oldVector old_separated Represents vector_nonzero)
open EPI.Incidence.Coble.PlaneBlowup (ray ray_eq ray_rev)
open scoped Matrix
include hν in
theorem normalized_old_label (r : Fin 9) (b : Bool) :
    MarkLine.rationalAt 1 (contact (point e) (Image.label (r,b))) ≫ normalIso.inv =
      older r b := by
  let u := oldVector e r b
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (vector_nonzero (old_separated e r) b)
  have n : u i ≠ 0 := hi
  let z : Fin 2 → K := ![0,u i.rev / u i]
  have a : Represents (oldVector e r b) i z := by
    refine ⟨rfl,u i,n,?_⟩
    funext k
    change u k = u i * ray i (u i.rev / u i) k
    by_cases c : k = i
    · rw [c,ray_eq,mul_one]
    have t : k = i.rev := by fin_cases k <;> fin_cases i <;> simp_all
    rw [t,ray_rev,mul_div_cancel₀ _ n]
  apply (cancel_mono iC).mp
  rw [OldNodes.older,(OldNodes.old_sections V h.apart r).choose_spec.1,
    OldNodes.tangent_chart _ a,Category.assoc]
  exact finite_tangent e r b h.apart (normalIso.inv ≫ iC) hν i n

include hν o g in
theorem auxiliary_binary_cut (atlas : LabelFrame.Atlas V) :
    (oldIdeal a h).comap (σ₁ 4) =
      Hypersurface.ideal ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
        (auxiliaryForm e).property) :=
  auxiliary_trace o g normalIso atlas (normalized_old_label (h:=h) normalIso hν 0 false)
    (normalized_old_label (h:=h) normalIso hν 2 false)

end
end EPI.Incidence.Coble.TwoWeights.Applications
