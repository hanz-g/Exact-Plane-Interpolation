import EPIPaperICommonFastModelPrescribedOrders
import EPIPaperICommonFastModelAuxiliaryLine

/-! I, §7.5. The marked twist on the normalization and both ordered auxiliary charts. -/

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
/-! I, §7.5. The marked Cartier divisor on the actual ramified model has its entire ordinary degree at the fourth puncture. -/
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
open EPI.FastChain.LineCover (cut_over_iso)

theorem Ramified.normalized_mark : B.σ.ker.comap (u.D.ν ≫ B.i) = x.specialPoint.ker := by
  have := u.D.iso
  have t : (x.specialPoint ≫ u.D.ν) ≫ b = 𝟙 _ := by
    rw [Category.assoc,u.D.base,u.D.mark]
  have := (x.specialPoint ≫ u.D.ν).isClosedImmersion_of_comp_eq_id t
  have s : ⊤ ≤ (x.specialPoint ≫ u.D.ν) ⁻¹ᵁ u.D.O :=
    (Scheme.preimage_eq_top_of_closedPoint_mem _ u.D.inside).ge
  rw [comap_comp,B.point]
  exact (cut_over_iso u.D.ν u.D.O x.specialPoint s).symm

/-- In the chosen coordinate the entire ordinary degree of the pole
line is placed at infinity. No branch character is altered. -/
theorem Ramified.pole_presentation (r : ℕ) :
    ∃ c : ∀ i, (u.D.q i).ker.IsEffectiveCartier,
      LineBundleClass.pullback u.D.ν
        (LineBundleClass.pullback B.i (LineBundleClass.mk (poleLine B.mark_cartier r))) =
      correction (fun i => LineBundleClass.mk (withPole (c i))) ![0,0,0,(r:ℤ)] := by
  let : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
  have : IsIntegral (space K 1) := IsIntegral.of_isIso (CurveEuler.standard K).inv
  have : IsProper (space K 1 ↘ SpecOf K) := ProjCoordinates.proper K 1
  have : SmoothOfRelativeDimension 1 (space K 1 ↘ SpecOf K) := ProperBridge.smooth_space K 1
  obtain ⟨c,h⟩ := on_four_points (CurveEuler.standard K) (CurveEuler.standard_ground K)
    u.D.q u.D.rational
  refine ⟨c,h _ _ ?_⟩
  rw [LineBundleClass.pullback_comp,LineBundleClass.pullback_mk,eulerDegree_mk]
  have a := pole_degree B.mark_cartier r (u.D.ν ≫ B.i) x.specialPoint u.D.mark B.normalized_mark
  exact a.trans (by simp [Fin.sum_univ_succ])
end

section
/-! I, §7.5. One ordinary generator, one chart per node, and both orders for every nonnegative pole twist. -/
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
open TwistedNode
open EPI.FastChain (inner inner_succ left right LongModel ShortModel)
variable {e₀ : IsPrimitiveRoot ξ (16*n)} {f₀ : IsPrimitiveRoot η (6*n)}
    {m : Ten → ℤ} {z μ' : ℤ} {lam σ₀ : ℚ}
    {L : LongModel n m z lam} {S : ShortModel n m μ' σ₀}
open EPI.FastChain.Coarse
variable {B} (F : Auxiliary B e₀ f₀ L S)
open EPI.FastChain.Overlap (OnFibre fibreIdeal)

/-- Orders of the subline on a pair of covering axes. The pole line
has been moved to the right puncture of the second pair. -/
def subOrders (m j r : ℕ) : ℤ × ℤ := (initialOrder m j,(j : ℤ) - m*(r:ℤ))

theorem Auxiliary.ordered (r : ℕ) :
    ∃ (v : OnFibre B.i (F.obj r) u.D.O)
      (l : EPI.FastChain.Coarse.Chart B.charts.long e₀ (F.obj r) F.long)
      (s : EPI.FastChain.Coarse.Chart B.charts.short f₀ (F.obj r) F.short),
      TwoOrders e₀ v l (-subOrders (16*n) F.long 0) ∧
      TwoOrders f₀ v s (-subOrders (6*n) F.short r) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨c,z⟩ := B.pole_presentation r
  obtain ⟨t,l,s⟩ := B.residual_orders e₀ f₀ (poleLine B.mark_cartier r) c z
  obtain ⟨p,hp⟩ := TwoOrders.pole_ideal F.ordinary F.l F.hl _ l
  obtain ⟨q,hq⟩ := TwoOrders.pole_ideal F.ordinary F.s F.hs _ s
  refine ⟨t.prod (fibreIdeal F.ordinary),p,q,?_,?_⟩
  · simp [subOrders,graphOrder,initialOrder,Prod.neg_mk] at hp ⊢; exact hp
  simp [subOrders,graphOrder,initialOrder,Prod.neg_mk] at hq ⊢; exact hq
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
