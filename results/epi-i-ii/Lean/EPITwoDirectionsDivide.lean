import EPICommonTangentDirection

/-! Divisibility of binary forms can be checked in the two affine charts.
No choice of slope and no separability of the binary forms is needed. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial PlaneBlowup EPIShared.ActualAtSitesMatrix EPIOneMarkedRees
open Image Bridge Smoothing Seam EPI.PolynomialJet
universe u
variable {K : Type u} [Field K] {m n : ℕ} {f g : Bin K}

def clearSlope (i : Fin 2) (q : Polynomial K) : Bin K :=
  ∑ j ∈ q.support, C (q.coeff j) * X i.rev ^ j * X i ^ (q.natDegree-j)

theorem clear_eval (i : Fin 2) (q : Polynomial K) (x : Fin 2 → K) (e : x i ≠ 0) :
    eval x (clearSlope i q) = x i ^ q.natDegree * q.eval (x i.rev / x i) := by
  rw [clearSlope,map_sum,Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul,map_mul,map_pow,map_pow,eval_C,eval_X,eval_X,div_pow]
  have h := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  have t : x i ^ q.natDegree = x i ^ (q.natDegree-j) * x i ^ j := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [t]
  field_simp

theorem scale_ray (i : Fin 2) (x : Fin 2 → K) (e : x i ≠ 0) (h : f.IsHomogeneous m) :
    eval x f = x i ^ m * eval (PlaneBlowup.ray i (x i.rev / x i)) f := by
  have u : x i • PlaneBlowup.ray i (x i.rev / x i) = x := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases t : j = i
    · rw [t,ray_eq,mul_one]
    have : j = i.rev := by fin_cases i <;> fin_cases j <;> first | rfl | exact (t rfl).elim
    rw [this,ray_rev,mul_div_cancel₀ _ e]
  rw [← h.eval_smul,u]

variable [Infinite K]

theorem slope_dvd (i : Fin 2) (h : f.IsHomogeneous m) (w : g.IsHomogeneous n)
    (q : Polynomial K)
    (d : ∀ t, eval (PlaneBlowup.ray i t) g = eval (PlaneBlowup.ray i t) f * q.eval t) :
    f ∣ X i ^ (m+q.natDegree+1) * g := by
  refine ⟨X i ^ (n+1) * clearSlope i q, ?_⟩
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,eval_X,pow_succ,pow_succ]
  by_cases e : x i = 0
  · simp [e]
  rw [clear_eval i q x e,scale_ray i x e w,scale_ray i x e h,d,pow_add]
  ring

omit [Infinite K] in
theorem remove_axes {a b : ℕ} (h₀ : f ∣ X 0 ^ a * g) (h₁ : f ∣ X 1 ^ b * g) :
    f ∣ g := by
  have h : IsRelPrime (X 0 : Bin K) (X 1) :=
    (prime_X : Prime (X 0 : Bin K)).irreducible.isRelPrime_iff_not_dvd.mpr
      (mt X_dvd_X.mp (by decide))
  have h' : IsRelPrime ((X 0 : Bin K)^a) (X 1 ^ b) := h.pow_left.pow_right
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Bin K)
  have u := gcd_isUnit_iff_isRelPrime.mpr h'
  exact ((dvd_gcd h₀ h₁).trans (gcd_mul_right' g _ _).dvd).trans
    (by simpa only [one_mul] using mul_dvd_mul (show _ ∣ (1 : Bin K) from u.dvd) (dvd_refl g))

open EPI.Leading
theorem binary_dvd {z : K × K} (a : f ∈ markedIdeal z ^ m) (b : g ∈ markedIdeal z ^ n)
    (d : ∀ i, onAxis K (strict z i m f) ∣ onAxis K (strict z i n g)) :
    top m (EPI.PolynomialJet.shift z f) ∣ top n (EPI.PolynomialJet.shift z g) := by
  have aux (i : Fin 2) : ∃ r : ℕ, top m (EPI.PolynomialJet.shift z f) ∣
      X i ^ r * top n (EPI.PolynomialJet.shift z g) := by
    obtain ⟨q,e⟩ := d i
    refine ⟨_,slope_dvd i (homogeneousComponent_isHomogeneous _ _) (homogeneousComponent_isHomogeneous _ _) q ?_⟩
    intro t
    have p := congrArg (Polynomial.eval t) e
    rw [Polynomial.eval_mul,axis_eval,axis_eval,exceptional_value i a rfl,exceptional_value i b rfl] at p
    exact p
  obtain ⟨_,h⟩ := aux 0
  obtain ⟨_,k⟩ := aux 1
  exact remove_axes h k

end
end EPI.Incidence.Coble.TwoWeights.Radial
