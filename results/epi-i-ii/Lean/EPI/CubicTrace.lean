import EPI.CubicGraph

/-! The one missing coefficient on the cubic distinguishes equality
in the ordinary intersection bound. Covers all orders, including zero. -/
namespace EPI.Cubic
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open Polynomial
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K]

def point (t : K) : K × K := (t,t^3)

theorem point_injective : Function.Injective (point (K := K)) :=
  fun _ _ h => congrArg Prod.fst h

theorem map_center (t : K) :
    (markedIdeal (point t)).map (restrict K).toRingHom ≤ Ideal.span {X - C t} := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change restrict K (markedGenerator (point t) i) ∈ Ideal.span {X - C t}
  rw [Ideal.mem_span_singleton,dvd_iff_isRoot,IsRoot,markedGenerator,map_sub,restrict_C]
  fin_cases i
  · change eval t (restrict K (MvPolynomial.X 0) - C t) = 0
    rw [restrict_x,eval_sub,eval_X,eval_C,sub_self]
  · change eval t (restrict K (MvPolynomial.X 1) - C (t^3)) = 0
    rw [restrict_y,eval_sub,eval_pow,eval_X,eval_C,sub_self]

theorem trace_power {m : ℕ} {f : R K} {t : K}
    (hf : f ∈ markedIdeal (point t) ^ m) :
    (X - C t) ^ m ∣ restrict K f := by
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono (map_center t) m
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (restrict K).toRingHom hf

section Product
variable [Fintype ι] (x : ι → K) (n : ι → ℕ)

def divisor : K[X] := ∏ i, (X - C (x i)) ^ n i

theorem divisor_monic : (divisor x n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

theorem divisor_degree : (divisor x n).natDegree = ∑ i, n i := by
  unfold divisor
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]

theorem divisor_next : (divisor x n).nextCoeff = -(∑ i, (n i : K) * x i) := by
  unfold divisor
  rw [Monic.nextCoeff_prod _ _ (fun i _ => (monic_X_sub_C _).pow _)]
  simp only [(monic_X_sub_C _).nextCoeff_pow,nextCoeff_X_sub_C,nsmul_eq_mul,mul_neg,
    Finset.sum_neg_distrib]

theorem trace_dvd (hx : Function.Injective x) (f : R K)
    (hf : ∀ i, f ∈ markedIdeal (point (x i)) ^ n i) : divisor x n ∣ restrict K f := by
  unfold divisor
  refine Finset.prod_dvd_of_coprime ?_ (fun i _ => trace_power (hf i))
  intro i _ j _ hij
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (hx.ne hij)))).pow

/-- In the boundary case the next-to-leading coefficient of the prescribed
product must vanish if the trace is nonzero. -/
theorem lossless {D : ℕ} (hD : 0 < D) (hx : Function.Injective x)
    (hm : 3*D ≤ ∑ i, n i) (hw : ∑ i, (n i : K) * x i ≠ 0)
    (f : R K) (hd : f.totalDegree ≤ D)
    (hf : ∀ i, f ∈ markedIdeal (point (x i)) ^ n i) : curve K ∣ f := by
  apply (curve_dvd f).mpr
  obtain ⟨g,hg⟩ := trace_dvd x n hx f hf
  have hshape := restrict_shape hd
  rw [hg] at hshape ⊢
  by_cases hz : g = 0
  · rw [hz,mul_zero]
  have he := natDegree_mul (divisor_monic x n).ne_zero hz
  rw [divisor_degree] at he
  have hdeg : (divisor x n * g).natDegree = 3 * D := by omega
  have hc : g.natDegree = 0 := by omega
  have hzero : (divisor x n * g).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega),hdeg]
    exact hshape.2 hD
  have e := eq_C_of_natDegree_eq_zero hc
  have hz' : g.coeff 0 ≠ 0 := fun h => hz (e.trans (by rw [h,map_zero]))
  rw [e,nextCoeff_mul_C,divisor_next] at hzero
  exact (mul_ne_zero (neg_ne_zero.mpr hw) hz' hzero).elim

end Product
end
end EPI.Cubic
