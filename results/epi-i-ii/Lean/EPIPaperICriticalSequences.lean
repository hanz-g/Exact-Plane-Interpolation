import EPIPaperITwoCriticalDegrees
import EPIPaperIIsotropicCap

/-! I, Proposition 9.1. Uniformity in both variables from sequences
of the two critical tests only. Exactness for one system may be
proved on a different marking from exactness for the next. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}

abbrev TenOrders := Fin 10 → ℕ

def testDegree (m : TenOrders) (d : ℕ) : Prop :=
  ∃ k, critical (jetLength m) k ∧ (d+1 = k ∨ tri k < jetLength m ∧ d = k)

theorem test_near {n : TenOrders} (e : ∃ i, 0 < n i)
    (a : testDegree n d) : |(d:ℝ)-radius (realOrders n)| < 2 := by
  obtain ⟨k,c,b⟩ := a
  obtain ⟨l,u⟩ := critical_interval e c (d:=d) (by omega)
  rw [Fintype.card_fin,Nat.cast_ofNat] at u
  exact abs_lt.mpr ⟨l,by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]⟩

theorem pair_iff {n : TenOrders} {k : ℕ} (e : ∃ i, 0 < n i) (c : critical (jetLength n) k) :
    CriticalPrime n k ↔ ∀ d, testDegree n d → upperAt n d := by
  refine ⟨fun h j _ => ?_, fun g => (critical_pair e c).mpr ?_⟩
  · have a := generic_all_cutoffs (K:=ℚ) c h (j+1)
    exact ((genericDim_eq_iff (j+1) n).mpr ((genericExact_iff_primeTest _ _).mp a)).le
  exact ⟨g _ ⟨k,c,Or.inl (Nat.sub_add_cancel (show 1 ≤ k from critical_positive e c))⟩,
    fun l => g _ ⟨k,c,Or.inr ⟨l,rfl⟩⟩⟩

def sequenceRank (x : Fin 10 → ℝ) : Prop :=
  ∀ (n : ℕ → TenOrders) (d : ℕ → ℕ), (∀ t i, 0 < n t i) →
    Tendsto (fun t => radius (realOrders (n t))) atTop atTop →
    Tendsto (fun t => unitOrder (realOrders (n t))) atTop (𝓝 x) →
    (∀ t, testDegree (n t) (d t)) → ∀ᶠ t in atTop, upperAt (n t) (d t)

theorem uniform_pair (g : sequenceRank x) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ n : TenOrders, (∀ i, 0 < n i) →
      M ≤ radius (realOrders n) → radius (x - unitOrder (realOrders n)) < r →
      ∀ d, testDegree n d → upperAt n d := by
  by_contra! h
  choose n a b c d e f using fun t : ℕ =>
    h (1/((t:ℝ)+1)) (by positivity) t
  have u : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have v : Tendsto (fun t => radius (realOrders (n t))) atTop atTop :=
    tendsto_atTop_mono b u
  have w : Tendsto (fun t => unitOrder (realOrders (n t))) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have p : Tendsto (fun t : ℕ => (t:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) u
    refine EPI.Quartet.Asymptotic.bounded_change p (tendsto_const_nhds (x:=x i)) 1
      (Eventually.of_forall fun t => ?_)
    rw [abs_sub_comm]
    exact (coord_bound (x-unitOrder (realOrders (n t))) i).trans (c t).le
  obtain ⟨t,q⟩ := (g n d a v w e).exists
  exact f t q

end
end EPI.Directional
