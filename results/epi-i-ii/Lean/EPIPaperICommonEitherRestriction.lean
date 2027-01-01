import EPIPaperICommonOneRestriction

/-! One can discard either top test, keeping just the predecessor on that side. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]


variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)


theorem either_restriction (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p) :
    let T := TwoWeights.remainder D a c
    let df := profileSize i C G D R q p a c (a-1)
    let ds := profileSize i G C D N p q c a (c-1)
    let mf := profileSize i C G D R q p a c a
    let ms := profileSize i G C D N p q c a c
    ThroughArc v D (max (q*a) (p*c))
      (min (h0 v (T-fast)+mf+ds) (h0 v (T-slow)+ms+df) : ℕ) := by
  intro T df ds mf ms
  obtain ⟨W,o,e,k⟩ := arc_after F S R N u hq hp
  refine ⟨W,o,e,fun n m => Int.ofNat_le.mpr ?_⟩
  have g := k D a c n d ha hc ((le_max_left _ _).trans m) ((le_max_right _ _).trans m)
  rcases le_or_gt 0 T.1 with t|t
  · have x := (F.charts (C.cls R) D T).one_bound R nf q p c ha t
      (P:=commonResidual F S R N D T q p a c) inf_le_left
    have y := (S.charts (G.cls N) D T).one_bound N ns p q a hc t
      (P:=commonResidual F S R N D T q p a c) inf_le_right
    refine g.estimate.trans ?_
    change finrank K (commonResidual F S R N D T q p a c) + (df+ds) ≤ _
    change _ + df ≤ _ + mf at x
    change _ + ds ≤ _ + ms at y
    omega
  have x : df ≤ mf := predecessor_le i C G D R q p c ha
  have y : ds ≤ ms := predecessor_le i G C D N p q a hc
  exact (g.negative e X Y d t).trans (show df+ds ≤ _ by omega)

end
end EPI.Incidence.Coble.TwoWeights.Disk
