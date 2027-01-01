import EPIPaperICommonLinkedConclusion

/-! Original Proposition 3.2, with the fast row already selected on the
single actual image left by the slow row. No RanksFixed over all other
images and no Ready/vanishing hypothesis for either residual. -/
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
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]
open CentralJets Cusp Germ MarkedCharts
variable {v : Ten → K × K} {f s : Bin K}
open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed
variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]
variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)
variable {D : Div} {q p a c : ℕ}

theorem actual_by_single_slow_image
    (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    (j : ℤ)
    (df : profileSize i C G D R q p a c (a-1) = 0)
    (ds : profileSize i G C D N p q c a (c-1) = 0)
    (top : (profileSize i G C D N p q c a c:ℤ) ≤
      pair (TwoWeights.remainder D a c) slow - slowLoss D a c j)
    (fast_test : FastTest F S R N D (TwoWeights.remainder D a c)
      q p a c (fastLoss D a j)) :
    Conclusion v D (TwoWeights.remainder D a c) (max (q*a) (p*c)) := by
  let T := TwoWeights.remainder D a c
  have y : ThroughArc v D (max (q*a) (p*c))
      (max (h0 v (T-fast):ℤ) ((h0 v (T-slow):ℤ)+pair T slow-(euler T-euler D))) := by
    obtain ⟨W,o,A⟩ := arc_after F S R N u hq hp
    obtain ⟨e,b⟩ := A.sharp F S R N nf ns d ha hc fast_test
    refine ⟨W,o,e,fun w hw => ?_⟩
    have k := b w hw
    rw [df,ds,Int.natCast_zero,zero_add,add_zero] at k
    refine k.trans (max_le_max le_rfl ?_)
    change (h0 v (TwoWeights.remainder D a c-slow):ℤ) +
      (profileSize i G C D N p q c a c:ℤ) - fastLoss D a j ≤
      (h0 v (TwoWeights.remainder D a c-slow):ℤ) +
        pair (TwoWeights.remainder D a c) slow -
          (euler (TwoWeights.remainder D a c)-euler D)
    rw [loss_sum D a c j]
    omega
  refine ⟨y.generic,y,fun hs hf rf rs => y.optimal d ?_⟩
  have x := usual_window (d:=0) (by simpa using hf) hs (by simp) rf rs
  simpa only [linkedTarget,Int.natCast_zero,add_zero] using x

end
end EPI.Incidence.Coble.TwoWeights.Disk
