import EPIPaperICommonFastModelOriginalGraphs
import EPIPaperICommonDescentGraphBaseChange
import EPIPaperICommonChainTameNode

/-! I, §7.2. Fix twenty graph sections simultaneously. Every power change realizes their multiplied characters at the two actual nodes. -/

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
/-! I, §7.2. Choose twenty graph sections before choosing any divisor or subdivision. -/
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
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open EPI.FastChain.Plumbing (actual_cut)

/-- The same twenty graph sections can be used for every scalar divisor
and for the determinant, independently of the later power base change. -/
structure Graphs (s : OriginalNodes x y u) where
  L : Uniformization (localBase y.base (k _)) (specializeAt k u.coord.longPair)
    s.first.u s.first.v 16
  M : Uniformization (localBase y.base (k _)) (specializeAt k u.coord.shortPair)
    s.second.u s.second.v 6
  ξ : K
  η : K
  e : IsPrimitiveRoot ξ 16
  f : IsPrimitiveRoot η 6
  long : ∀ i, 0 < i → i ≤ 15 → PathGraph u longRoute L e i
  short : ∀ i, 0 < i → i ≤ 5 → PathGraph u shortRoute M f i

theorem OriginalNodes.graphs (s : OriginalNodes x y u)
    (q : IsPullback k b y.base (origin K)) : Nonempty (Graphs s) := by
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  have : Flat y.base := (x.coarse y).2.2.1
  obtain ⟨c,v⟩ := u.thickness x y s.first s.second
  obtain ⟨L⟩ := s.first.uniformize (branch_over u.coord 0) (branch_over u.coord 1) q
    (by decide : 16 ≠ 0) c
  obtain ⟨M⟩ := s.second.uniformize (branch_over u.coord 2) (fourth_over u.coord) q
    (by decide : 6 ≠ 0) v
  obtain ⟨ξ,e⟩ := EPI.FastChain.frame_root 15 K
  obtain ⟨η,f⟩ := EPI.FastChain.frame_root 5 K
  obtain ⟨p,q⟩ := s.all_graphs q L M e f
  exact ⟨⟨L,M,ξ,η,e,f,fun i a b => (p i a b).some,fun i a b => (q i a b).some⟩⟩
end

section
/-! I, §7.2. Synchronize both local roots without changing any global morphism or the embedding of fields. -/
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
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open EPI.FastChain.Plumbing (actual_cut)
variable (G : Graphs s₀)

def CoherentRoots (G : Graphs s₀) (B : Ramified s₀ D q) : Prop :=
  PowerSeries.expand n hn G.L.q.toPowerSeries = B.charts.long.q.toPowerSeries^n ∧
  PowerSeries.expand n hn G.M.q.toPowerSeries = B.charts.short.q.toPowerSeries^n

include B in
theorem Graphs.coherent (G : Graphs s₀) :
    ∃ B' : Ramified s₀ D q, CoherentRoots G B' ∧
      B'.i = B.i ∧ B'.σ = B.σ ∧ B'.n₀ = B.n₀ ∧ B'.embedding = B.embedding := by
  have := B.flat
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  obtain ⟨L,hL⟩ := s₀.first.tower (branch_over u.coord 0) (branch_over u.coord 1)
    G.L B.square hn D.w B.charts.fibre
  obtain ⟨M,hM⟩ := s₀.second.tower (branch_over u.coord 2) (fourth_over u.coord)
    G.M B.square hn D.w B.charts.fibre
  let Z : Charts s₀ D B.square := ⟨B.charts.fibre,L,M⟩
  exact ⟨{B with charts := Z},⟨hL,hM⟩,rfl,rfl,rfl,rfl⟩
end

section
/-! I, §7.2. The fifteen pulled-back graph ideals have their expected characters on the common ramified model. -/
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
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open EPI.FastChain.Plumbing (actual_cut)
variable (G : Graphs s₀)
open Reciprocal

omit [IsLocallyNoetherian Z] in
theorem Ramified.away {σ : SpecOf (PowerSeries K) ⟶ y.target} {x₀ : Z}
    (a : σ ≫ y.base = 𝟙 _) (c : σ (closedPoint (PowerSeries K)) = k x₀)
    (d : IsPullback k b y.base (origin K)) (z : Z) (e : z ≠ x₀) :
    B.i z ∈ (σ.ker.comap w).support.compl := by
  have := y.proper
  rw [support_comap]
  change w (B.i z) ∈ σ.ker.support.compl
  rw [show w (B.i z) = k z from congrArg (fun f : Z ⟶ y.target => f z) B.square]
  exact away_from_graph a c d e

theorem CoherentRoots.long (h : CoherentRoots G B) (d : IsPullback k b y.base (origin K))
    (a : IsPrimitiveRoot ξ (16*n)) (i : ℕ) (l : 0 < i) (v : i ≤ 15) :
    let I := (G.long i l v).coarse.σ.ker.comap w
    Nonempty (AtNode B.charts.long a (i*n) I) ∧
    ∀ z : Z, z ≠ longPoint u.D → B.i z ∈ I.support.compl := by
  have := y.proper
  have := B.flat
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : Flat y.base := (x.coarse y).2.2.1
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  let S := (G.long i l v).coarse
  have e := branch_over u.coord 0
  exact ⟨S.weight_after B.charts.long a (actual_cut _ e d) (actual_cut _ e B.charts.fibre)
    D.w h.1 l (Nat.lt_succ_of_le v),B.away S.base S.hits d⟩
end

section
/-! I, §7.2. The five short-path graphs on that same model with the same base change. -/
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
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open EPI.FastChain.Plumbing (actual_cut)
variable (G : Graphs s₀)
open Reciprocal

theorem CoherentRoots.short (h : CoherentRoots G B) (d : IsPullback k b y.base (origin K))
    (a : IsPrimitiveRoot ξ (6*n)) (i : ℕ) (l : 0 < i) (v : i ≤ 5) :
    let I := (G.short i l v).coarse.σ.ker.comap w
    Nonempty (AtNode B.charts.short a (i*n) I) ∧
    ∀ z : Z, z ≠ shortPoint u.D → B.i z ∈ I.support.compl := by
  have := y.proper
  have := B.flat
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : Flat y.base := (x.coarse y).2.2.1
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  let S := (G.short i l v).coarse
  have e := branch_over u.coord 2
  exact ⟨S.weight_after B.charts.short a (actual_cut _ e d) (actual_cut _ e B.charts.fibre)
    D.w h.2 l (Nat.lt_succ_of_le v),B.away S.base S.hits d⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
