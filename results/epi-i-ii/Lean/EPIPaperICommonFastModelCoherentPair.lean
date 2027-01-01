import EPIPaperICommonFastModelOrdinaryAndAxisOrders
import EPIPaperICommonCoarseHorizontalTwists

/-! I, §7.5. Both prescribed coherent sheaves on the same ramified total curve, the ordinary open, the two charts and the geometric mark. -/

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
/-! I, §7.5. One coherent sheaf on the ramified coarse curve with the correct generic restriction. -/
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
    [IsLocallyNoetherian y.target]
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
open EPI.FastChain.LineCover (withPole_opposite)
open EPI.FastChain.Coarse
open scoped nonZeroDivisors

omit [CharZero K] [IsAlgClosed K] in
include q in
theorem flat_fraction : Flat γ := by
  have r : Module.Flat (PowerSeries K) (Laurent K) :=
    IsLocalization.flat (Laurent K) (PowerSeries K)⁰
  exact MorphismProperty.of_isPullback q.flip
    (Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr r))

theorem Ramified.along_graph {I : R.IdealSheafData} (p : SectionOrUnit π I) :
    Along γ I.sheaf (B.pointLine p)⁻¹ := by
  have := flat_fraction (q:=q)
  rw [Ramified.pointLine,withPole_opposite,inv_inv]
  exact along_ideal γ _

/-- The actual coherent sheaf on the ramified *total* curve, before
choosing charts or any representatives of the two generic classes. -/
def Graphs.realizes (C : LineBundleClass y.target) (m : Ten → ℤ) (M : R.Modules) :=
  Twist (G.ideal w) (LineBundleClass.pullback w C) (vertexValue m ∘ atSlot) M

theorem Graphs.realization (w : R ⟶ y.target) (C : LineBundleClass y.target) (m : Ten → ℤ) :
    ∃ M : R.Modules, G.realizes (w:=w) C m M := twist _ _ _

variable {G} {C : LineBundleClass y.target} {m : Ten → ℤ} {M : R.Modules}

theorem Graphs.realizes.fraction (r : G.realizes (w:=w) C m M) :
    Along γ M (G.fraction B C m) := by
  have := flat_fraction (q:=q)
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  exact Twist.along γ r (fun i => B.pointLine (G.sections i D))
    (fun i => B.along_graph (G.sections i D))
end

section
/-! I, §7.5. The same total sheaf has the prescribed long and short weights and unchanged marked open. -/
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
open EPI.FastChain.Coarse
variable {G} {C : LineBundleClass y.target} {m : Ten → ℤ} {M : R.Modules}

theorem weight_bounds (hn : n ≠ 0) (i : Slot) :
    longWeight n i < 16*n ∧ shortWeight n i < 6*n := by
  have p := Nat.pos_of_ne_zero hn
  cases i with
  | inl i =>
    exact ⟨Nat.mul_lt_mul_of_pos_right (show i.val+1 < 16 by omega) p, Nat.mul_pos (by decide) p⟩
  | inr i =>
    exact ⟨Nat.mul_pos (by decide) p, Nat.mul_lt_mul_of_pos_right (show i.val+1 < 6 by omega) p⟩

theorem Graphs.realizes.charts (r : G.realizes (w:=w) C m M) (c : CoherentRoots G B)
    (d₀ : IsPullback k b y.base (origin K)) (e : IsPrimitiveRoot ξ (16*n))
    (f₀ : IsPrimitiveRoot η (6*n)) :
    Nonempty (EPI.FastChain.Coarse.Chart B.charts.long e M (-contribution (longWeight n) m)) ∧
    Nonempty (EPI.FastChain.Coarse.Chart B.charts.short f₀ M (-contribution (shortWeight n) m)) ∧
    (∀ i, u.D.O ≤ B.i ⁻¹ᵁ (G.ideal w i).support.compl) ∧
    (∀ i, ⊤ ≤ B.σ ⁻¹ᵁ (G.ideal w i).support.compl) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have t := c.at_slot B G d₀ e f₀
  exact ⟨Twist.chart B.charts.long e r (longWeight n) (fun i => (weight_bounds hn i).1)
      (fun i => (t i).1),
    Twist.chart B.charts.short f₀ r (shortWeight n) (fun i => (weight_bounds hn i).2)
      (fun i => (t i).2.1),
    fun i => (t i).2.2, fun i => B.along_mark (t i).2.2⟩
end

section
/-! I, §7.5. The open of the total family disjoint from all twenty graphs contains the entire marked section. -/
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
open EPI.FastChain.Coarse
variable {C : LineBundleClass y.target} {m : Ten → ℤ} {M : R.Modules}

/-- The common ordinary open of the *total* family. It contains the
whole marking, even though the generic fibre may meet each graph. -/
def Graphs.ordinary (w : R ⟶ y.target) : R.Opens :=
  ⨅ i, (G.ideal w i).support.compl

omit [IsLocallyNoetherian Z] in
theorem Graphs.ordinary_le (i : Slot) : G.ordinary w ≤ (G.ideal w i).support.compl :=
  iInf_le _ i

theorem Graphs.ordinary_contains (c : CoherentRoots G B)
    (d₀ : IsPullback k b y.base (origin K)) (e : IsPrimitiveRoot ξ (16*n))
    (f₀ : IsPrimitiveRoot η (6*n)) :
    u.D.O ≤ B.i ⁻¹ᵁ G.ordinary w ∧ ⊤ ≤ B.σ ⁻¹ᵁ G.ordinary w := by
  suffices h : u.D.O ≤ B.i ⁻¹ᵁ G.ordinary w from ⟨h,B.along_mark h⟩
  intro z hz
  change B.i z ∈ ((⨅ i, (G.ideal w i).support.compl : R.Opens) : Set R)
  rw [TopologicalSpace.Opens.coe_iInf,Set.mem_iInter]
  exact fun i => (c.at_slot B G d₀ e f₀ i).2.2 hz

variable {G}

omit [IsLocallyNoetherian Z] in
theorem Graphs.realizes.ordinary (r : G.realizes (w:=w) C m M)
    [IsLocallyNoetherian R] :
    Along (G.ordinary w).ι M (LineBundleClass.pullback ((G.ordinary w).ι ≫ w) C) := by
  rw [← LineBundleClass.pullback_comp]
  exact Twist.away _ r (fun i z _ => G.ordinary_le i z.property)
end

section
/-! I, §7.5. The same sheaf on the actual ramified family gives all four pieces of line data. -/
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
open EPI.FastChain.Coarse
variable (e : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))

/-- A single sheaf on the original ramified model, including the
generic line, its ordinary class and both completed coordinates.
No triviality of gluing scalars is imposed. -/
structure TotalLine (C : LineBundleClass y.target) (m : Ten → ℤ)
    (T : InvertibleSheaf Y) where
  obj : R.Modules
  signed : G.realizes (w:=w) C m obj
  finite : obj.IsFinitePresentation
  regular : Regular obj
  generic : (Scheme.Modules.pullback γ).obj obj ≅ T.obj
  ordinary : Along (G.ordinary w).ι obj (LineBundleClass.pullback ((G.ordinary w).ι ≫ w) C)
  long : EPI.FastChain.Coarse.Chart B.charts.long e obj (-contribution (longWeight n) m)
  short : EPI.FastChain.Coarse.Chart B.charts.short f₀ obj (-contribution (shortWeight n) m)

theorem Graphs.total_line (c : CoherentRoots G B) (d₀ : IsPullback k b y.base (origin K))
    {C : LineBundleClass y.target} {m : Ten → ℤ} {T : InvertibleSheaf Y}
    (v : LineBundleClass.mk T = G.fraction B C m) :
    Nonempty (TotalLine B G e f₀ C m T) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨M,r⟩ := G.realization w C m
  obtain ⟨⟨p⟩,⟨q⟩,_⟩ := r.charts B c d₀ e f₀
  exact ⟨⟨M,r,Twist.finite r,Twist.regular r,((r.fraction B).iso v).some,r.ordinary,p,q⟩⟩
end

section
/-! I, §7.5. The simultaneous scalar and determinant extensions on one and the same ramified model. -/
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
open EPI.FastChain.Coarse
variable (e : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))

/-- Both actual lines on the same ramified total curve with their
signed horizontal decompositions and the same marked section. -/
theorem Graphs.total_lines (c : CoherentRoots G B) (d₀ : IsPullback k b y.base (origin K)) {D₀ : Div}
    (hd : Nonnegative D₀) :
    ∃ (L : Factor o l d r g G (actualOriginalSwiftScalarBundle a t D₀) (oldClass D₀).2)
      (H : Factor o l d r g G (actual_swift_model_conormal a h) (fun _ => 1))
      (T M : InvertibleSheaf Y),
      Nonempty (TotalLine B G e f₀ L.coarse (oldClass D₀).2 T) ∧
      Nonempty (TotalLine B G e f₀ H.coarse (fun _ => 1) M) ∧
      Nonempty ((lineOn B.n₀ T).obj ≅ (A.fastOn D₀).obj) ∧
      Nonempty ((lineOn B.n₀ M).obj ≅ (conormalBundle A.C.cartier).obj) ∧
      u.D.O ≤ B.i ⁻¹ᵁ G.ordinary w ∧ ⊤ ≤ B.σ ⁻¹ᵁ G.ordinary w ∧
      (B.σ.ker.comap γ).comap B.n₀ = A.markAtThree := by
  obtain ⟨L,H,T,M,p,q,a,b,z⟩ := G.given_lines o l d r g B d₀ hd
  obtain ⟨i,j⟩ := G.ordinary_contains B c d₀ e f₀
  exact ⟨L,H,T,M,G.total_line B e f₀ c d₀ p,G.total_line B e f₀ c d₀ q,a,b,i,j,z⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
