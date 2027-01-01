import EPIPaperIShrinkingParallel

/-! Strictness on all effective nonzero signed integral classes. Exceptional components are included. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

def StrictAt (p : ι → K × K) (w : ι → ℝ) : Prop :=
  ∀ (d : ℤ) (b : ι → ℤ), 0 ≤ d → (d,b) ≠ (0,0) →
    0 < planeDim (fun i => (b i).toNat) p (d.toNat+1) →
      (∑ i, w i*(b i:ℝ)) < (d:ℝ)

theorem proposition_fourteen_one (v : ∀ i, 0 < w i)
    (s : radius w = 1) (l : 3 < ∑ i, w i)
    (a : ∀ R, 0 < R → 0 ≤ ε R) (g : Tendsto (fun R => R*ε R) atTop atTop)
    (h : Shrinking p w ε) : StrictAt p w := by
  intro d b hd nz u
  by_contra! f
  let m := fun i => (b i).toNat
  have j : (d.toNat:ℝ) ≤ ∑ i, w i*(m i:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hd]
    exact f.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by
        rw [← Int.cast_natCast, Int.cast_le];unfold m;omega) (v i).le)
  have e := h.parallel v s g u j
  rcases hd.eq_or_lt with r|r
  · subst d
    simp only [Int.toNat_zero,Nat.cast_zero,zero_smul] at e
    have z : ∀ i, b i ≤ 0 := by
      intro i
      have t := congrFun e i
      change ((b i).toNat:ℝ) = 0 at t
      have : (b i).toNat = 0 := by exact_mod_cast t
      omega
    have f' : ∑ i, w i * (b i:ℝ) < 0 := by
      apply Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (v i).le
        (by exact_mod_cast z i))
      by_contra! c
      apply nz
      refine Prod.ext rfl (funext fun i => ?_)
      have k := nonneg_of_mul_nonneg_right (c i (Finset.mem_univ _)) (v i)
      exact le_antisymm (z i) (by change 0 ≤ b i;exact_mod_cast k)
    exact f'.not_ge (by simpa using f)
  exact u.ne' (h.parallel_empty v s a l (by omega) e)

open EPI.Incidence.Coble EPI.Ten.Nagata

theorem strict_ten {P : Fin 10 → K × K} {w : Fin 10 → ℝ}
    (h : StrictAt P w) : StrictlyNef P 1 w := by
  intro A g n
  rw [pairing,one_mul,sub_pos]
  exact h A.1 A.2 g.1 n (effective_positive g)

end
end EPI.Directional
