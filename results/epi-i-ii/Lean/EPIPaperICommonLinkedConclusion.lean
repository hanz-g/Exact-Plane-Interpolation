import EPIPaperICommonRoomTest

/-! The conclusion of I, Proposition 3.2, including signed residual dimensions and the same-disk strengthening. -/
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


def Conclusion (v : Ten → K × K) (D T : Div) (n : ℕ) : Prop :=
  let δ := euler T - euler D
  let m := max (h0 v (T-fast):ℤ) ((h0 v (T-slow):ℤ) + pair T slow - δ)
  (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤ m ∧ ThroughArc v D n m ∧
    (pair T slow ≤ δ → δ ≤ pair T fast - 1 →
      (h0 v (T-fast):ℤ) ≤ max 0 (euler (T-fast)) →
      (h0 v (T-slow):ℤ) ≤ max 0 (euler (T-slow)) → ExactOnDisk v D n)

def SlowBound (i : Function.Injective v) (C : Realized K (strict v fast))
    (G : Realized K (strict v slow)) (D T : Div) (q p a c : ℕ) (es : ℤ) : Prop :=
  ∃ N : G.rows, profileSize i G C D N p q c a (c-1) = 0 ∧
    (profileSize i G C D N p q c a c : ℤ) ≤ pair T slow - es

theorem by_rank (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    (j : ℤ) (slow_test : SlowBound i C G D (TwoWeights.remainder D a c) q p a c (slowLoss D a c j))
    (fast_test : RanksFixed F D (TwoWeights.remainder D a c) q p a c (fastLoss D a j)) :
    Conclusion v D (TwoWeights.remainder D a c) (max (q*a) (p*c)) := by
  obtain ⟨N,d₁,t⟩ := slow_test
  have y := slow_first F S N u nf ns d ha hc hq hp fast_test t
  dsimp only at y
  rw [d₁,Int.natCast_zero,add_zero,← loss_sum] at y
  refine ⟨y.generic,y,fun hs hf rf rs => y.optimal d ?_⟩
  have x := usual_window (d:=0) (by simpa using hf) hs (by simp) rf rs
  simpa only [linkedTarget,Int.natCast_zero,add_zero] using x

end
end EPI.Incidence.Coble.TwoWeights.Disk
