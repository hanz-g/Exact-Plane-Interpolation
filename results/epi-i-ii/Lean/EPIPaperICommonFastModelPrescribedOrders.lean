import EPIPaperICommonCoarseSimultaneousOrders
import EPIPaperICommonFastModelCoherentPair

/-! I, §7.5. A simultaneous coherent realization with actual orders on both charts of the ramified model. -/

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
/-! I, §7.5. Actual orders on the two cyclic charts from a four-point presentation of the residual line. -/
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

/-- Simultaneous orders of the residual line on the two actual
completed charts of the ramified total model. -/
theorem Ramified.residual_orders (P : InvertibleSheaf R)
    (c : ∀ i, (u.D.q i).ker.IsEffectiveCartier) {d₀ : Fin 4 → ℤ}
    (h₀ : LineBundleClass.pullback u.D.ν (LineBundleClass.pullback B.i (LineBundleClass.mk P)) =
      correction (fun i => LineBundleClass.mk (withPole (c i))) d₀) :
    ∃ v : OnFibre B.i P.obj u.D.O,
      TwoOrders e₀ v (lineChart B.charts.long e₀ P) ((16*n:ℕ)*d₀ 0,(16*n:ℕ)*d₀ 1) ∧
      TwoOrders f₀ v (lineChart B.charts.short f₀ P) ((6*n:ℕ)*d₀ 2,(6*n:ℕ)*d₀ 3) := by
  obtain ⟨v,t⟩ := ordinary_frame (i:=B.i) u.coord P c h₀
  have z (i : Fin 3) : ArcOrder (u.coord.branch i) (v.gen₀.onPreimage u.D.ν) (d₀ i.castSucc) :=
    (arcs_first u.coord i) ▸ t i.castSucc
  have w : ArcOrder u.coord.lastBranch (v.gen₀.onPreimage u.D.ν) (d₀ 3) :=
    (arcs_last u.coord) ▸ t 3
  exact ⟨v,line_orders (a:=(d₀ 0,d₀ 1)) e₀ B.charts.long P v (z 0) (z 1),
    line_orders (a:=(d₀ 2,d₀ 3)) f₀ B.charts.short P v (z 2) w⟩
end

section
/-! I, §7.5. The actual scalar or determinant line and the twenty horizontal corrections realize the four paired orders. -/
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
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀) {C : LineBundleClass y.target} {m : Ten → ℤ} {P : InvertibleSheaf Y}

/-- One coherent line on the ramified model, together with the
actual punctured generators used to calculate its two pairs of orders. -/
theorem Graphs.ordered_line (c : CoherentRoots G B)
    (d₀ : IsPullback k b y.base (origin K)) (v : LineBundleClass.mk P = G.fraction B C m)
    (z : ∀ i, (u.D.q i).ker.IsEffectiveCartier) {r : Fin 4 → ℤ}
    (e : LineBundleClass.pullback u.D.ν (LineBundleClass.pullback k C) =
      correction (fun i => LineBundleClass.mk (withPole (z i))) r) :
    ∃ (T : TotalLine B G e₀ f₀ C m P) (a : OnFibre B.i T.obj u.D.O),
      TwoOrders e₀ a T.long (paired_orders (16*n) (longWeight n) m (r 0) (r 1)) ∧
      TwoOrders f₀ a T.short (paired_orders (6*n) (shortWeight n) m (r 2) (r 3)) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨L,h⟩ := mk_surjective (LineBundleClass.pullback w C)
  have h₀ : LineBundleClass.pullback B.i (LineBundleClass.mk L) =
      LineBundleClass.pullback k C := by rw [h,LineBundleClass.pullback_comp,B.square]
  obtain ⟨b,p,q⟩ := B.residual_orders e₀ f₀ L z (by rw [h₀];exact e) (d₀:=r)
  have f := c.at_slot B G d₀ e₀ f₀
  obtain ⟨M,r₀,a,w₀⟩ := with_correction π (vertexValue m ∘ atSlot)
    (I:=G.ideal w) (fun i => (f i).2.2) L b
  obtain ⟨l,v₁⟩ := w₀ B.charts.long e₀ (longWeight n)
    (fun i => (weight_bounds hn i).1) (fun i => (f i).1)
  obtain ⟨s,v₂⟩ := w₀ B.charts.short f₀ (shortWeight n)
    (fun i => (weight_bounds hn i).2) (fun i => (f i).2.1)
  rw [h] at r₀
  have t : G.realizes (w:=w) C m M := r₀
  let T : TotalLine B G e₀ f₀ C m P :=
    ⟨M,t,Twist.finite t,Twist.regular t,((t.fraction B).iso v).some,t.ordinary,l,s⟩
  exact ⟨T,a,p.adjust v₁,q.adjust v₂⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
