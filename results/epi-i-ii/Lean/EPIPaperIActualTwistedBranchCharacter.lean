import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The original twisted node character along a normalized branch.
The actual `PowerSeries.expand` substitutes the native coarse coordinate
u=x^m. Every character-r section on the regular branch has a unique
degree-r prefix and a true coarse series. No global line is selected. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K]
variable {m r : ℕ} {ξ : K}

theorem branch_character_coefficients (h : IsPrimitiveRoot ξ m)
    (hm : m ≠ 0) (hr : r < m) (f : PowerSeries K) :
    PowerSeries.rescale ξ f = ξ ^ r • f ↔
      ∀ n, n % m ≠ r → PowerSeries.coeff n f = 0 := by
  have hpow (n : ℕ) : ξ ^ n = ξ ^ r ↔ n % m = r := by
    rw [(h.isOfFinOrder hm).pow_eq_pow_iff_modEq, ← h.eq_orderOf]
    change n % m = r % m ↔ n % m = r
    rw [Nat.mod_eq_of_lt hr]
  constructor
  · intro e n hn
    have c := congrArg (fun s : PowerSeries K => PowerSeries.coeff n s) e
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul] at c
    by_contra! hnz
    exact hn ((hpow n).mp (mul_right_cancel₀ hnz c))
  · intro e
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]
    by_cases hn : n % m = r
    · rw [(hpow n).mpr hn]
    · rw [e n hn, mul_zero, mul_zero]

/-- Literal readback after the regular coordinate prefix x^r and coarse substitution x^m. -/
theorem branch_prefix_expand_coeff (hm : m ≠ 0) (hr : r < m)
    (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ r * PowerSeries.expand m hm f) =
      if n % m = r then PowerSeries.coeff (n / m) f else 0 := by
  classical
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hnr : r ≤ n
  · rw [ite_eq_left hnr, PowerSeries.coeff_expand]
    by_cases hd : m ∣ n - r
    · obtain ⟨k,hk⟩ := hd
      have en : n = r + m * k := (Nat.add_sub_of_le hnr).symm.trans
        (congrArg (fun a => r + a) hk)
      have hmod : n % m = r := by
        rw [en, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have hdiv : n / m = k := by
        rw [en, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm),
          Nat.div_eq_of_lt hr, zero_add]
      rw [ite_eq_left ⟨k,hk⟩, hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm),
        ite_eq_left hmod, hdiv]
    · have hmod : n % m ≠ r := by
        intro e
        apply hd
        refine ⟨n/m,?_⟩
        have en := Nat.mod_add_div n m
        rw [e] at en
        omega
      rw [ite_eq_right hd, ite_eq_right hmod]
  · have hmod : n % m ≠ r := by
      intro e
      exact hnr (e ▸ Nat.mod_le n m)
    rw [ite_eq_right hnr, ite_eq_right hmod]

theorem branch_character_expansion (h : IsPrimitiveRoot ξ m)
    (hm : m ≠ 0) (hr : r < m) (f : PowerSeries K) :
    PowerSeries.rescale ξ f = ξ ^ r • f ↔
      ∃! g : PowerSeries K, f = PowerSeries.X ^ r * PowerSeries.expand m hm g := by
  constructor
  · intro e
    have hs := (branch_character_coefficients h hm hr f).mp e
    let g : PowerSeries K := PowerSeries.mk (fun k => PowerSeries.coeff (r + m*k) f)
    have hg : f = PowerSeries.X ^ r * PowerSeries.expand m hm g := by
      apply PowerSeries.ext
      intro n
      rw [branch_prefix_expand_coeff hm hr]
      by_cases hn : n % m = r
      · rw [ite_eq_left hn]
        change _ = PowerSeries.coeff (n/m) (PowerSeries.mk (fun k =>
          PowerSeries.coeff (r + m*k) f))
        rw [PowerSeries.coeff_mk, ← hn, Nat.mod_add_div]
      · rw [ite_eq_right hn, hs n hn]
    refine ⟨g,hg,?_⟩
    intro g' hg'
    apply PowerSeries.ext
    intro k
    have e' := congrArg (fun s : PowerSeries K => PowerSeries.coeff (r+m*k) s)
      (hg'.symm.trans hg)
    have hmod : (r + m*k) % m = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hdiv : (r + m*k) / m = k := by
      rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm),
        Nat.div_eq_of_lt hr, zero_add]
    simp only [branch_prefix_expand_coeff hm hr, hmod, hdiv] at e'
    exact e'
  · rintro ⟨g,hg,_⟩
    apply (branch_character_coefficients h hm hr f).mpr
    intro n hn
    rw [hg, branch_prefix_expand_coeff hm hr, ite_eq_right hn]

theorem branch_character_closed_value_zero (h : IsPrimitiveRoot ξ m)
    (hm : m ≠ 0) (hr : r < m) (hr0 : r ≠ 0) (f : PowerSeries K)
    (hf : PowerSeries.rescale ξ f = ξ ^ r • f) :
    f.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply (branch_character_coefficients h hm hr f).mp hf
  simpa only [Nat.zero_mod] using hr0.symm

end
end EPI.Incidence.Coble.TwistedNode
