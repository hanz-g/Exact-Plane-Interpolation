import EPIPaperICommonFastModelActualNodes
import EPIPaperICommonPlumbingRamification
import EPIPaperICommonPlumbingGeometricMark

/-! I, §7.1. The same geometric curve, marked ideal, measured equations and four oriented arcs work at every common subdivision of the two chains. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.1. The two exact cyclic charts of indices 16n and 6n come from a single finite base change of the original marked contraction. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]
open EPI.FastChain.Plumbing (powerBase Uniformization specializeAt transport branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {R : Scheme.{u}} {w : R ⟶ y.target}
    {π : R ⟶ SpecOf (PowerSeries K)} {j : Z ⟶ R} {n : ℕ} {hn : n ≠ 0}

/-- Both exact power covers on a single global base change, retaining the
coordinates from the special normalization and the marked node labels. -/
structure Charts (s : OriginalNodes x y u)
    (d : IsPullback w π y.base (powerBase K hn)) [IsClosedImmersion j]
    (a₀ : j ≫ w = k) where
  fibre : IsPullback j b π (origin K)
  long : Uniformization (localBase π (j _)) (specializeAt j u.coord.longPair)
    (transport a₀ _ s.first.u) (transport a₀ _ s.first.v) (16*n)
  short : Uniformization (localBase π (j _)) (specializeAt j u.coord.shortPair)
    (transport a₀ _ s.second.u) (transport a₀ _ s.second.v) (6*n)

theorem OriginalNodes.charts (s : OriginalNodes x y u)
    (d : IsPullback w π y.base (powerBase K hn)) [IsClosedImmersion j]
    (a₀ : j ≫ w = k) (h₀ : IsPullback j b π (origin K)) : Nonempty (Charts s d a₀) := by
  have := y.proper
  have : IsProper π := MorphismProperty.of_isPullback d inferInstance
  have : Flat π := MorphismProperty.of_isPullback d (x.coarse y).2.2.1
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  obtain ⟨v,t⟩ := u.thickness x y s.first s.second
  obtain ⟨c⟩ := s.first.chart_after (branch_over u.coord 0) (branch_over u.coord 1)
    (by decide : 16 ≠ 0) v a₀ hn d.w h₀
  obtain ⟨e⟩ := s.second.chart_after (branch_over u.coord 2) (fourth_over u.coord)
    (by decide : 6 ≠ 0) t a₀ hn d.w h₀
  exact ⟨⟨h₀,c,e⟩⟩
end

section
/-! I, §7.1. Marking, both normalized power charts and the original geometric generic fibre on the same proper flat model. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]
open EPI.FastChain.Plumbing (powerBase Uniformization specializeAt transport branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {R : Scheme.{u}} {w : R ⟶ y.target}
    {π : R ⟶ SpecOf (PowerSeries K)} {j : Z ⟶ R} {n : ℕ} {hn : n ≠ 0}
open EPI.FastChain.Plumbing (finite_change marked_generic fixed_fibre fixed_mark)
variable {Y : Scheme.{u}} {γ : Y ⟶ R} {α : Y ⟶ SpecOf (Laurent K)}

/-- Data shared by the two rank tests. The new fraction field maps into the
old geometric field by the specified embedding, which need not be the
default inclusion of the latter's original fraction field. -/
structure Ramified (s : OriginalNodes x y u) (d : IsPullback w π y.base (powerBase K hn))
    (q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))) where
  proper : IsProper π
  flat : Flat π
  finite : IsFinite w
  baseFlat : Flat w
  i : Z ⟶ R
  closed : IsClosedImmersion i
  square : i ≫ w = k
  charts : let _ : IsClosedImmersion i := closed
           Charts s d square
  σ : SpecOf (PowerSeries K) ⟶ R
  base : σ ≫ π = 𝟙 _
  through : σ ≫ w = powerBase K hn ≫ x.section₀ ≫ y.c
  kernel : σ.ker = (x.section₀ ≫ y.c).ker.comap w
  U : R.Opens
  marked : ⊤ ≤ σ ⁻¹ᵁ U
  smooth : SmoothOfRelativeDimension 1 (U.ι ≫ π)
  inside : i ⁻¹ᵁ U ≤ u.D.O
  point : σ.ker.comap i = (x.specialPoint ≫ u.D.ν).ker
  embedding : Laurent K →+* Geometric K
  n₀ : A.C.ideal.subscheme ⟶ Y
  geometric : IsPullback n₀ (A.C.ideal.subscheme ↘ Spec (.of (Geometric K))) α
    (PlaneBase.ofRing embedding)
  same : n₀ ≫ γ ≫ w = x.q ≫ y.c
  mark : (σ.ker.comap γ).comap n₀ = A.markAtThree

theorem OriginalNodes.ramified (s : OriginalNodes x y u)
    (d : IsPullback w π y.base (powerBase K hn))
    (q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K))))
    (a₀ : IsPullback k b y.base (origin K)) : Nonempty (Ramified s d q) := by
  obtain ⟨_,hp,hf,a₁,g₁,m₁,_⟩ := x.coarse y
  obtain ⟨i,v,t⟩ := fixed_fibre d a₀
  have : IsClosedImmersion (EPI.FastChain.Completion.center K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion i := MorphismProperty.of_isPullback t.flip inferInstance
  obtain ⟨c⟩ := s.charts d v t
  obtain ⟨U,z,z₀,z₁⟩ := u.smooth
  obtain ⟨σ,a,hσ,ks,ps,ms,hs⟩ := fixed_mark d a₁ v z
  obtain ⟨al,r,o,e,m⟩ := marked_generic (generic_inj K) d g₁ q ks
  obtain ⟨f,bf⟩ := finite_change d
  refine ⟨⟨MorphismProperty.of_isPullback d hp,MorphismProperty.of_isPullback d hf,f,bf,
    i,inferInstance,v,c,σ,a,hσ,ks,_,ms,hs,?_,ps.trans u.mark.symm,algebraMap _ _,r,o,e,
    m.trans m₁⟩⟩
  change (i ≫ w) ⁻¹ᵁ U.val ≤ _
  rw [v]
  exact z₁
end

section
/-! I, §7.1. The original contraction, its two lifts and its marked coordinates are independent of the ramification index chosen for the tests. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
open EPI.FastChain.Plumbing (powerBase)
open CategoryTheory.Limits

/- Fix the original contraction and coordinates before choosing the
subdivision used by either rank test. -/
include o l d r g x in
theorem all_indices (a₀ : IsPullback k b y.base (origin K)) :
    ∃ (_s : IsSeparated b) (_i : IsClosedImmersion k)
      (_t : IsLocallyNoetherian y.target) (_z : IsLocallyNoetherian Z)
      (u : OriginalFrame x y ψ k b) (s : OriginalNodes x y u),
      ∀ (n : ℕ) (hn : n ≠ 0),
        let d := IsPullback.of_hasPullback y.base (powerBase K hn)
        let q := IsPullback.of_hasPullback (pullback.snd y.base (powerBase K hn))
          (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))
        Nonempty (Ramified s d q) := by
  obtain ⟨s,i,t,z,u,⟨v⟩⟩ := original_nodes o l d r g x y a₀
  exact ⟨s,i,t,z,u,v,fun _ _ => v.ramified _ _ a₀⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
