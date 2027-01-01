import EPIPaperICommonLinkedConclusion

/-! I, Proposition 3.2 from the curve hypotheses only. The witness may depend on the fixed subspace. -/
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


def LinkedComparison : Prop :=
  ∀ (D : Div) (q p a c : ℕ), 0 ≤ D.1 → 0 < q → 0 < p → 0 < a → 0 < c →
    let T := TwoWeights.remainder D a c
    let j := floorCost p q c
    SlowBound i C G D T q p a c (slowLoss D a c j) →
    MeetsFixed F D T q p a c (fastLoss D a j) →
    Conclusion v D T (max (q*a) (p*c))

theorem proposition_3_2 (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f) :
    LinkedComparison F := by
  intro D q p a c d hq hp ha hc T j t m
  exact by_rank F S u nf ns d ha hc hq hp j t (m.ranks F)

end
end EPI.Incidence.Coble.TwoWeights.Disk
