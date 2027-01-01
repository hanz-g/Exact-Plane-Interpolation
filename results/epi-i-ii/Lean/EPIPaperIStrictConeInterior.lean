import EPIPaperIParallelMultiples
import EPIPaperIEqualRayStrictNef

/-! Interior strictness in I, Corollary 9.5. No numerical strip,
differentiability, or uniform threshold over the entire open cone
is needed. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w y : ι → ℝ} {U : Set (ι → ℝ)}

theorem parallel_exact (h : asymptoticCone L U) (a : w ∈ U)
    (hd : 0 < d) (e : realOrders b = (d:ℝ) • w) :
    ∃ k : ℕ, 2 ≤ k ∧ genericExact L (fun i => k*b i) (k*d+1) := by
  obtain ⟨R,g⟩ := h.2 {w} isCompact_singleton (Set.singleton_subset_iff.mpr a)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let k := n+2
  have r : 0 < (k:ℝ)*d := by
    have hk : 0 < k := Nat.succ_pos _
    positivity
  have hw : radius w = 1 := (h.1.1 a).2
  have j : realOrders (fun i => k*b i) = ((k:ℝ)*d) • w := by
    rw [mul_smul,← e]
    funext i
    simp only [realOrders,Nat.cast_mul,Pi.smul_apply,smul_eq_mul]
  have m : radius (realOrders (fun i => k*b i)) = (k:ℝ)*d := by
    rw [j,radius_smul,abs_of_pos r,hw,mul_one]
  refine ⟨k,by unfold k;omega,g _ ?_ ?_ ?_ _⟩
  · intro i
    have z : 0 < realOrders (fun i => k*b i) i := by
      rw [j,Pi.smul_apply,smul_eq_mul]
      exact mul_pos r ((h.1.1 a).1 i)
    unfold realOrders at z
    exact_mod_cast z
  · rw [m]
    apply hn.le.trans
    exact_mod_cast (show n ≤ k*d by
      exact (show n ≤ k by unfold k;omega).trans (Nat.le_mul_of_pos_right _ hd))
  · apply Set.mem_singleton_iff.mpr
    funext i
    rw [unitOrder,m,j,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ r.ne']

theorem strict_interior (h : asymptoticCone L U) (a : w ∈ U)
    (v : ∀ n D, planeDim n p D = genericDim n D)
    (s : 3 < ∑ i, w i) (hd : 0 < d) (t : 0 < planeDim b p (d+1)) :
    (∑ i, w i * b i) < (d:ℝ) := by
  refine lt_of_le_of_ne (positive_of_cone h a v b d t) ?_
  intro e
  have u : realOrders b = (d:ℝ) • w :=
    supporting h.1 a (by exact_mod_cast hd) e (fun _ l => positive_of_cone h l v b d t)
  obtain ⟨k,hk,l⟩ := parallel_exact h a hd u
  obtain ⟨sq,can⟩ := parallel_arithmetic (h.1.1 a).2 s hd u
  exact t.ne' (exact_null_multiple v sq can hk l)

open EPI.Incidence.Coble EPI.Ten.Nagata

theorem strictly_nef_of_cone {U : Set (Fin 10 → ℝ)} {w : Fin 10 → ℝ}
    {P : Fin 10 → K × K} (h : asymptoticCone L U) (a : w ∈ U)
    (v : ∀ n D, planeDim n P D = genericDim n D) (s : 3 < ∑ i, w i) :
    StrictlyNef P 1 w := by
  intro A g n
  rw [pairing,one_mul,sub_pos]
  have t := effective_positive g
  have u := (h.1.1 a).1
  rcases g.1.eq_or_lt with z|z
  · rw [← z,Int.cast_zero]
    have b := positive_of_cone h a v _ _ t
    rw [← z,Int.toNat_zero,Nat.cast_zero] at b
    have m : ∀ i, A.2 i ≤ 0 := by
      intro i
      have j := (Finset.single_le_sum (f := fun i => w i * (ordersOf A i:ℝ))
        (fun l _ => mul_nonneg (u l).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans b
      have l := nonpos_of_mul_nonpos_right j (u i)
      have q : ordersOf A i ≤ 0 := by exact_mod_cast l
      unfold ordersOf at q
      omega
    apply Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (u i).le
      (by exact_mod_cast m i))
    by_contra! c
    apply n
    refine Prod.ext z.symm (funext fun i => ?_)
    have l := c i (Finset.mem_univ _)
    have j := nonneg_of_mul_nonneg_right l (u i)
    exact le_antisymm (m i) (by change 0 ≤ A.2 i; exact_mod_cast j)
  · have j := strict_interior h a v s (show 0 < A.1.toNat by omega) t
    rw [← Int.cast_natCast,Int.toNat_of_nonneg g.1] at j
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) j
    intro i _
    apply mul_le_mul_of_nonneg_left _ (u i).le
    rw [← Int.cast_natCast,Int.cast_le]
    unfold ordersOf
    omega

end
end EPI.Directional
