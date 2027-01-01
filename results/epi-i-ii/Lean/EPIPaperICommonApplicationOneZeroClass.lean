import EPIPaperICommonApplicationPrimitiveRelativeLine
import EPIPaperICommonApplicationTraceIsZero

/-! The three class tests for an extension: the marked generic line, degree one on the old component, and degree zero on the bridge. -/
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

def oldDegree (C : LineBundleClass Y₀) :=
  let _ : (P₀).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
  LineBundleClass.eulerDegree K (LineBundleClass.pullback old C)

def bridgeDegree (C : LineBundleClass Y₀) :=
  let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  LineBundleClass.eulerDegree K (LineBundleClass.pullback br C)

def MarkedRows.RelativePole.ExtendsAs
    (C : LineBundleClass Y₀) (E : InvertibleSheaf A.G.ideal.subscheme) : Prop :=
  LineBundleClass.pullback L.q C = LineBundleClass.mk E ∧ oldDegree o C = 1 ∧ bridgeDegree g C = 0

include data in
theorem class_lifts (u : L.ExtendsAs o g H E) (hd : E.eulerDegree κ = 1) :
    let _ : (P₀).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    ∃ Q : Spec (.of (PowerSeries K)) ⟶ Y₀, Q ≫ π₀ = 𝟙 _ ∧
      (∃ d : Q.ker.IsEffectiveCartier, mk d.toInvertibleSheaf = H⁻¹) ∧
      Q.ker.comap br = ⊤ ∧
      (∀ b : Bool, (Q.ker.comap old).comap
        (OldNodes.tangentPoint (SlowContacts.separated (opens e)) b) = ⊤) ∧
      (∃ p : RationalSection K (Q.ker.comap old), p.x ≫ old = k₀ ≫ Q) ∧
      ∃ z : Γ(E.obj,⊤), z ≠ 0 ∧
        ∃ r : RationalSection κ (E.zeroIdealSheaf z),
          r.x (IsLocalRing.closedPoint κ) ∉ E.obj.nonvanishingLocus z ∧ r.x ≫ L.q = γη ≫ Q := by
  intro P
  let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  have sq : IsPullback L.q (A.G.ideal.subscheme ↘ Spec (.of κ)) π₀ γ := by
    rw [same_generic K]
    exact L.square
  have : IsIntegral Y₀ := (A.same_fibre_integral L.q sq data).1
  obtain ⟨N,rfl⟩ := mk_surjective H
  obtain ⟨x,d,b⟩ := u
  obtain ⟨f⟩ := mk_eq_mk_iff.mp ((LineBundleClass.pullback_mk L.q N).symm.trans x)
  obtain ⟨z,hz⟩ := relative_primitive (E:=E) N L data f hd
  have nz : z ≠ 0 := by
    intro w
    rw [w,map_zero] at hz
    exact hz rfl
  rw [oldDegree,LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk] at d
  rw [bridgeDegree,LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk] at b
  obtain ⟨n,t₀,t₁,Q,w,c,r,hz',r',p,p'⟩ :=
    lifted_old_cut (E:=E) o g N L data f hz hd d b
  refine ⟨Q,w,?_,c.symm ▸ t₀,c.symm ▸ t₁,?_,_,n,r,hz',r'⟩
  · rw [c]
    exact ⟨N.isEffectiveCartier_zeroIdealSheaf nz,N.mk_toInvertibleSheaf_zeroIdealSheaf nz⟩
  · rw [c]
    exact ⟨p,p'⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
