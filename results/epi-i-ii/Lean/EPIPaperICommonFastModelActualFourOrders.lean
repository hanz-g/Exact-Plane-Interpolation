import EPIPaperICommonFastModelGivenGeometricOrders
import EPIPaperICommonFastModelFaithfulSpecialPower
import EPIPaperICommonCoarseReadOrderedColumns

/-! I, §7.5. The prescribed scalar and determinant in the loop construction. One power model and two ordered charts on all four arcs. -/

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
/-! I, §7.5. The ordered cover uses the scalar indexing of the original points and the permuted indexing of the chains. -/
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
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)

/-- Use the ordered scalar and determinant with the auxiliary chosen
in loop order.  Keep the ordinary frame even when the marked pole grows. -/
structure OrderedCover (P : OrderedLines (D₀:=D₀) B e₀ f₀ G L S)
    (F : Auxiliary B e₀ f₀ L S) (r : ℕ) where
  C : ExtensionCover F P.H P.J r
  gen : OnFibre B.i (F.obj r) u.D.O
  long : EPI.FastChain.Coarse.Chart B.charts.long e₀ (F.obj r) F.long
  short : EPI.FastChain.Coarse.Chart B.charts.short f₀ (F.obj r) F.short
  big : TwoOrders e₀ gen long (-subOrders (16*n) F.long 0)
  small : TwoOrders f₀ gen short (-subOrders (6*n) F.short r)

theorem OrderedLines.cover (r : ℕ) : Nonempty (OrderedCover P₀ F r) := by
  obtain ⟨c⟩ := F.extension_cover P₀.H P₀.J P₀.mark r
  obtain ⟨g,l,s,y,z⟩ := F.ordered r
  exact ⟨⟨c,g,l,s,y,z⟩⟩
end

section
/-! I, §7.5. The ordinary generators of all corrected power columns in the actual family. -/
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
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
variable {P₀ F} {r₀ : ℕ} (C : OrderedCover P₀ F r₀)
open EPI.FastChain.Overlap (columns)

abbrev OrderedCover.basis (N : ℕ) :
    ∀ j, OnFibre B.i (columns (dualOf (F.obj r₀)) (product (F.obj r₀) P₀.H.obj) P₀.J.obj N j)
      u.D.O :=
  C.gen.dual.col (C.gen.prod P₀.m) P₀.t N
end

section
/-! I, §7.5. Actual powers, fixed frames, both completed nodes and every paired order on the two branches. -/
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
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
variable {P₀ F} {r₀ : ℕ} (C : OrderedCover P₀ F r₀)
open EPI.FastChain.Overlap (columns)
variable {t₀ : Γ(Z,B.i ⁻¹ᵁ C.C.overlap)} (P : LiftedExtension C.C t₀)

/-- The actual power on the marked complement now has its two
completed nodes with orders fixed on all four branches at once. -/
theorem OrderedCover.both [IsLocallyNoetherian Z] (N : ℕ) :
    let a := scalar_orders L S (pair D₀ fast)
    let l := subOrders (16*n) F.long 0
    let s := subOrders (6*n) F.short r₀
    Nonempty (OrderedColumns B.i u.coord.longPair B.charts.long e₀
      (P.powerCharts N).far (C.basis N) l
      (chain_orders (inner 15 n) L.first + chain_orders (inner 15 n) L.second - l)
      (paired_orders (16*n) (longWeight n) (oldClass D₀).2 (a 0) (a 1))) ∧
    Nonempty (OrderedColumns B.i u.coord.shortPair B.charts.short f₀
      (P.powerCharts N).far (C.basis N) s
      (chain_orders (inner 5 n) S.first + chain_orders (inner 5 n) S.second - s)
      (paired_orders (6*n) (shortWeight n) (oldClass D₀).2 (a 2) (a 3))) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  have := P₀.H.finite
  have := P₀.J.finite
  obtain ⟨l,s⟩ := P.accepts_both N
  exact ⟨ordered_extension_read C.big P₀.ml P₀.tl l,
    ordered_extension_read C.small P₀.ms P₀.ts s⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
