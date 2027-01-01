import EPIPaperICommonApplicationOriginalTwoGonPoint
import EPIPaperICommonApplicationLiftMarkedGeneric
import EPIPaperICommonApplicationUniqueAuxiliary
import EPIPaperICommonApplicationObtainOriginalPole
import EPIPaperICommonApplicationSingleRelativePole

/-! A primitive section of any extension of multidegree (1,0) gives one and the same section over the original trait, the original geometric fibre and the old ruling. -/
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
local notation "π₀" => baseMap (gentleStrict V t) (diskMap V t)
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
local notation "κ" => Geometric K
local notation "γ" => PlaneBase.ofRing (genericMap K)
open Branch
open SpecialUnion (gentlePiece)
open ModifiedCentre (seam)
open OldNodes (star)
attribute [local instance] CurveEuler.groundOver
variable (o : Old a h) (g : Diagram a h ψ θ)
    (M : InvertibleSheaf (gentleStrict V t).subscheme) {z : Γ(M.obj,⊤)}
local notation "P₀" => ProjCoordinates.space K 1
local notation "old" => actualOriginalGentleOldComponent o
local notation "br" => actualOriginalGentleBridgeComponent g
local notation "i₀" => actualGentleCentralToTotal V t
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

include data in
theorem lifted_old_cut (nz : (i₀).pullbackSections M.obj ⊤ z ≠ 0)
    (hd : E.eulerDegree κ = 1) :
    let _ : (P₀).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback old).obj M).eulerDegree K = 1 →
    ((InvertibleSheaf.pullback br).obj M).eulerDegree K = 0 →
    let I := M.zeroIdealSheaf z
    let J := I.comap old
    let u := pullVia L.q j z
    u ≠ 0 ∧ I.comap br = ⊤ ∧
      (∀ b : Bool, J.comap (OldNodes.tangentPoint (SlowContacts.separated (opens e)) b) = ⊤) ∧
      ∃ Q : Spec (.of (PowerSeries K)) ⟶ Y₀, Q ≫ π₀ = 𝟙 _ ∧ Q.ker = I ∧
        ∃ r : RationalSection κ (E.zeroIdealSheaf u),
          r.x (IsLocalRing.closedPoint κ) ∉ E.obj.nonvanishingLocus u ∧
          r.x ≫ L.q = γη ≫ Q ∧ ∃ p : RationalSection K J, p.x ≫ old = k₀ ≫ Q := by
  intro aP aC da db I J u
  obtain ⟨c,⟨p⟩,k,b⟩ := actual_old_cut o g M nz da db
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : IsProper π₀ := data.family.proper
  have sq : IsPullback L.q (A.G.ideal.subscheme ↘ Spec (.of κ)) π₀ γ := by
    rw [same_generic K]
    exact L.square
  have h₀ := CurveEuler.central_square (e:=rfl) data.central (gentleStrict V t)
  have nq : L.q.pullbackSections M.obj ⊤ z ≠ 0 := by
    intro x
    have h := A.same_fibre_injective L.q sq data M
      (x.trans ((L.q.pullbackSections M.obj ⊤).map_zero).symm)
    exact nz ((congrArg ((i₀).pullbackSections M.obj ⊤) h).trans
      (((i₀).pullbackSections M.obj ⊤).map_zero))
  obtain ⟨n,Q,tQ,kQ,r,hr,d⟩ := lift_geometric_mark (E:=E) (M:=M) h₀ sq j hd nq c
  have f : old ≫ π₀ = ProjCoordinates.ground K 1 ≫ k₀ := by
    rw [← (actual_original_gentle_central_factors o g).1,Category.assoc,h₀.w,← Category.assoc]
    exact congrArg (fun u => u ≫ k₀) (old_ground o)
  refine ⟨n,k,b,Q,tQ,kQ,r,hr,?_,p,mark_over_section tQ kQ f p.base p.cut.le⟩
  change r.x ≫ L.q = PlaneBase.ofRing (genericMap K) ≫ Q at d
  rw [same_generic K] at d
  exact d

end
end EPI.Incidence.Coble.TwoWeights.Applications
