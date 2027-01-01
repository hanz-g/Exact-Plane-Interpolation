import EPIPaperICommonApplicationScalarTorus

/-! The largest length is attained in row zero. Its excess over the line degree is at most half the symmetric power, uniformly in the speed. -/
namespace EPI.Elliptic.Scalar
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights PowerSeries
variable {K S : Type*} [Field K] [Field S] {n : ℕ} {u : ℕ → ℕ}
    {l : ℕ → ℤ} {t b c : PowerSeries K} {v : Rows K n}


variable {x : ℤ} {d : ℕ} {w : Rows K n}

theorem paired_cutoff (p : Balanced n ((n:ℤ)-2*x) l) (e : (n:ℤ) - d = x)
    (i : Fin (n+1)) : n-i.val + weights n l i.val ≤ 2*d - 1 := by
  have h := p.comp i.val (by omega)
  have a := p.positive i.val (by omega)
  have b := p.positive (n-i.val) (by omega)
  unfold weights
  omega

theorem longest (p : Balanced n ((n:ℤ)-2*x) l)
    (i : Fin (n+1)) : n-i.val + weights n l i.val ≤ n+(l n).toNat := by
  have h := p.gentle.stair (n-i.val) (by omega) n (by omega)
  unfold weights
  omega

theorem top_bound (p : Balanced n ((n:ℤ)-2*x) l) (e : (n:ℤ) - d = x) :
    n+(l n).toNat ≤ d + n/2 := by
  have h := p.comp 0 (by omega)
  have k := p.gentle.stair n (by omega) 0 (by omega)
  have a := p.positive n (by omega)
  simp only [Nat.sub_zero] at h
  omega

def precision (n d : ℕ) := d + max 1 (n/2)

theorem half_cutoff (p : Balanced n ((n:ℤ)-2*x) l) (e : (n:ℤ) - d = x)
    (i : Fin (n+1)) : n-i.val + weights n l i.val ≤ precision n d :=
  (longest p i).trans ((top_bound p e).trans (Nat.add_le_add_left (le_max_right _ _) _))

theorem precision_lt (p : Balanced n ((n:ℤ)-2*x) l) (e : (n:ℤ) - d = x)
    (h : 1 < d) : d < precision n d ∧ precision n d < 2*d := by
  have := p.height
  unfold precision
  omega

theorem test.perturb (h : test t c u v)
    (s : ∀ i : Fin (n+1), n-i.val+u i.val ≤ d)
    (b : ∀ i, t^d ∣ w i - v i) : test t c u w := by
  intro i
  have r : t^d ∣ shift 1 (-c) w i - shift 1 (-c) v i := by
    unfold shift
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (b j) _
  exact (dvd_sub_left (h i)).mp ((pow_dvd_pow t (s i)).trans r)

theorem disc_injective {φ : PowerSeries K →+* PowerSeries S} (h : φ X ≠ 0) :
    Function.Injective φ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  by_contra z
  have w := (isUnit_divided_by_X_pow_order z).map φ
  have p := congrArg φ (X_pow_order_mul_divXPowOrder (f := x))
  rw [map_mul,map_pow,e] at p
  exact mul_ne_zero (pow_ne_zero _ h) w.ne_zero p

end
end EPI.Elliptic.Scalar
