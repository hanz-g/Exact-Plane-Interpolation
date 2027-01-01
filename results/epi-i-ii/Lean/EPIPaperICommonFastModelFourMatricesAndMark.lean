import EPIPaperICommonFastModelActualFourOrders
import EPIPaperICommonCoarseRankBoundFromFourMatrices

/-! I, §7.5. A single comparison on the marked curve gives the degeneration with the original branches and the prescribed generic fibre. -/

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
/-! I, §7.5. Specify the four rank-two tests in the original curve model. -/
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
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Pole (paired reverseMap)
open EPI.FastChain (inner_succ UnitTwist)
open EPI.FastChain.FirstRank (FourEnds)
variable {C} {N : ℕ} {G₀ : Frame (P.specialPower N) u.D.O (Fin (N+1))}

/-- Orders of the two target rows and the actual subline and
quotient. These orders are independent of the symmetric degree. -/
def OrderedCover.changes (G₀ : Frame (P.specialPower N) u.D.O (Fin (N+1))) : Prop :=
  let l₀ := chain_orders (inner 15 n) L.first
  let l₁ := chain_orders (inner 15 n) L.second
  let t₀ := chain_orders (inner 5 n) S.first
  let t₁ := chain_orders (inner 5 n) S.second
  let d := subOrders (16*n) F.long 0
  let e := subOrders (6*n) F.short r₀
  PairedMatrices (C.basis N) (P.powerCharts N).far G₀ u.coord.toChart
    (taylorMap (u.coord.z 0)) (taylorMap (u.coord.z 1)) B.charts.long.nz
    l₀ l₁ d (l₀ + l₁ - d) ∧
  PairedMatrices (C.basis N) (P.powerCharts N).far G₀ u.coord.toChart
    (taylorMap (u.coord.z 2)) (reverseMap K one_ne_zero) B.charts.short.nz
    t₀ t₁ e (t₀ + t₁ - e)
end

section
/-! I, §7.5. The pole data of both actual chains follow from the four tests. -/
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
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Pole (paired reverseMap)
open EPI.FastChain (inner_succ UnitTwist)
open EPI.FastChain.FirstRank (FourEnds)
variable {C} {N : ℕ} {G₀ : Frame (P.specialPower N) u.D.O (Fin (N+1))}
open EPI.FastChain.Overlap (columns_finite)

theorem OrderedCover.ends [IsLocallyNoetherian Z]
    (wl : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 15 n) (L.degree N j.val) a b)
    (ws : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 5 n) (S.degree N j.val) a b)
    (g : OrderedCover.changes P G₀) :
    Nonempty (FourEnds G₀ u.coord.α
      (paired N (inner 15 n) (inner 5 n) (L.degree N) (S.degree N)) (pair D₀ fast)) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  have := P₀.H.finite
  have := P₀.J.finite
  have := finite_dual (F.obj r₀)
  have := finite_product (F.obj r₀) P₀.H.obj
  have : ∀ j, (columns (dualOf (F.obj r₀)) (product (F.obj r₀) P₀.H.obj)
      P₀.J.obj N j).IsQuasicoherent := by
    intro j
    have := columns_finite (M:=dualOf (F.obj r₀)) (N:=product (F.obj r₀) P₀.H.obj)
      (P:=P₀.J.obj) N j
    infer_instance
  have := P.coherent N
  obtain ⟨⟨l⟩,⟨s⟩⟩ := C.both P N
  have hp := Nat.pos_of_ne_zero hn
  refine four_matrices u.coord B.punctured_affine l s ?_
    (long_target L S hp (pair D₀ fast) wl)
    (short_target L S hp (pair D₀ fast) ws) g.1 g.2
  have w := (inner_succ 15 hp).trans (Nat.mul_comm n 16)
  exact ⟨w.symm,w.symm,((inner_succ 5 hp).trans (Nat.mul_comm n 6)).symm⟩
end

section
/-! I, §7.5. A rank-two comparison for the chosen extension implies the degeneration used by both dimension tests. -/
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
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Pole (paired reverseMap)
open EPI.FastChain (inner_succ UnitTwist)
open EPI.FastChain.FirstRank (FourEnds)
variable {C} {N : ℕ} {G₀ : Frame (P.specialPower N) u.D.O (Fin (N+1))}
open EPI.FastChain.FirstRank (reframe)

/-- The precise simultaneous comparison needed of one change of
generators. The comparison near the marked point and the tests at
the four ends must use the same ordinary frame. -/
structure OrderedCover.Comparison (N : ℕ) where
  frame : Frame (P.specialPower N) u.D.O (Fin (N+1))
  changes : OrderedCover.changes P frame
  space : ModuleCat.{u} Γ(Z,B.i ⁻¹ᵁ C.C.U)
  ordinary : Module.Basis Bool Γ(Z,B.i ⁻¹ᵁ C.C.U) space
  adapted : Module.Basis Bool Γ(Z,B.i ⁻¹ᵁ C.C.U) space
  near : ∀ j, shrink (P.specialPower N) C.C.toOrdinary (frame j) =
      reframe (P.bases N).closed ordinary adapted j
  third : adapted.repr (ordinary true - ordinary false) true ∈
      ((x.specialPoint ≫ u.D.ν).ker.ideal ⟨_,C.C.affine_both.1⟩)^3

theorem OrderedCover.Comparison.degenerates [IsLocallyNoetherian Z]
    (h : OrderedCover.Comparison P N)
    (wl : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 15 n) (L.degree N j.val) a b)
    (ws : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 5 n) (S.degree N j.val) a b) :
    A.degenerates D₀ N (paired N (inner 15 n) (inner 5 n) (L.degree N) (S.degree N)) := by
  obtain ⟨c⟩ := OrderedCover.ends P wl ws h.changes
  exact P.degenerates N u.coord.different u.coord.nonzero P₀.det_iso P₀.scalar_iso
    (P.from_ends N h.frame c h.ordinary h.adapted h.near h.third)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
