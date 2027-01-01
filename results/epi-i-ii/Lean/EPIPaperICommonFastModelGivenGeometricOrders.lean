import EPIPaperICommonFastModelAuxiliaryAtInfinity

/-! I, §7.5. The original two line bundles and their frames on both completed nodes, with the loop reindexing retained. -/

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
/-! I, §7.5. Both ordinary frames with the two pairs of realized orders and both geometric comparisons. -/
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
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)

/-- The chain models are in loop order. The actual scalar bundle
continues to use the original marking of the ten points. -/
structure OrderedLines where
  scalar : LineBundleClass y.target
  det : LineBundleClass y.target
  T : InvertibleSheaf Y
  M : InvertibleSheaf Y
  J : TotalLine B G e₀ f₀ scalar (oldClass D₀).2 T
  H : TotalLine B G e₀ f₀ det (fun _ => 1) M
  scalar_iso : (lineOn B.n₀ T).obj ≅ (A.fastOn D₀).obj
  det_iso : (lineOn B.n₀ M).obj ≅ (conormalBundle A.C.cartier).obj
  mark : ⊤ ≤ B.σ ⁻¹ᵁ G.ordinary w
  t : OnFibre B.i J.obj u.D.O
  m : OnFibre B.i H.obj u.D.O
  tl : let a := scalar_orders L S (pair D₀ fast)
       TwoOrders e₀ t J.long (paired_orders (16*n) (longWeight n) (oldClass D₀).2 (a 0) (a 1))
  ts : let a := scalar_orders L S (pair D₀ fast)
       TwoOrders f₀ t J.short (paired_orders (6*n) (shortWeight n) (oldClass D₀).2 (a 2) (a 3))
  ml : TwoOrders e₀ m H.long
    (chain_orders (inner 15 n) L.first + chain_orders (inner 15 n) L.second)
  ms : TwoOrders f₀ m H.short
    (chain_orders (inner 5 n) S.first + chain_orders (inner 5 n) S.second)
end

section
/-! I, §7.5. Compute the determinant and scalar orders for the selected chain models on one ramified family. -/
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
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)

include o l d r g in
theorem Graphs.ordered_lines (c : CoherentRoots G B)
    (d₀ : IsPullback k b y.base (origin K)) (hd : Nonnegative D₀) :
    Nonempty (OrderedLines (D₀:=D₀) B e₀ f₀ G L S) := by
  obtain ⟨P,Q,T,M,p,q,⟨a₀⟩,⟨a₁⟩,_⟩ := G.given_lines o l d r g B d₀ hd
  obtain ⟨i,u₀,u₁⟩ := normalization_lines P Q L S d₀ (Nat.pos_of_ne_zero hn)
  obtain ⟨J,t,v,w⟩ := G.ordered_line B e₀ f₀ c d₀ p i u₀
  obtain ⟨H,m,x,y⟩ := G.ordered_line B e₀ f₀ c d₀ q i u₁
  obtain ⟨j,k⟩ := det_axis_orders L S (Nat.pos_of_ne_zero hn)
  rw [j] at x
  rw [k] at y
  exact ⟨⟨P.coarse,Q.coarse,T,M,J,H,a₀,a₁,(G.ordinary_contains B c d₀ e₀ f₀).2,
    t,m,v,w,x,y⟩⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
