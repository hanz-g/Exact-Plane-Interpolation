import EPIEllipticActualFiniteBoth
import EPIPaperICommonEffectivePeriodChoice093

/-! I, §10.1. Negative exponents by inversion and the two signed arithmetic tests on the limiting determinants. -/

namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed
open scoped Classical

section
/-! The nonsingular singleton and double-run conclusions over either choice of unit. -/
variable {K : Type*} [Field K] {u A X : K} {j n : ℕ}

def NoResonance (n : ℕ) (A X : K) : Prop :=
  A ≠ 0 ∧ A^2 ≠ 1 ∧ A^2 ≠ -1 ∧
    ∀ B : ℕ, n ≤ B → 4*B ≤ (n+1)^2 →
      ¬(2+(A^2+(A⁻¹)^2) = (B:K)*X^2 ∨ 2-(A^2+(A⁻¹)^2) = (B:K)*X^2)

theorem no_resonance (p : u ≠ 0) (o : EPI.Period.Aperiodic u)
    (l : 0 < j) (g : ¬ EPI.Period.Exceptional u n j)
    (e : A^2 = (u^j)^2) (f : X^2 = (EPI.Period.xi u)^2) :
    NoResonance n A X := by
  have hA : A^2 = (u^2)^j := by rw [e,← pow_mul,Nat.mul_comm,pow_mul]
  have hI : (A⁻¹)^2 = ((u⁻¹)^2)^j := by rw [inv_pow,hA,inv_pow,inv_pow]
  have h4 : u^(4*j) = (A^2)^2 := by
    rw [hA,← pow_mul,← pow_mul]
    congr 1
    omega
  have a := o (4*j) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    rw [d,zero_pow (by decide : 2 ≠ 0)] at hA
    exact pow_ne_zero _ (pow_ne_zero _ p) hA.symm
  · intro d; exact a (by rw [h4,d,one_pow])
  · intro d; exact a (by rw [h4,d,neg_sq,one_pow])
  · intro B hB hU h
    apply g
    refine ⟨B,hB,hU,?_⟩
    rw [hA,hI,f] at h
    exact h
end

section
/-! Use the original scalar for either sign of the integer exponent. -/
variable {K : Type*} [Field K] {u A X : K} {j n : ℕ}

/-- This also treats negative exponents by inverting the unit once.
The reciprocal trace and each of its two signs are unchanged. -/
theorem no_resonance_abs (p : u ≠ 0) (o : EPI.Period.Aperiodic u)
    {J : ℤ} (l : 0 < J.natAbs) (g : ¬ EPI.Period.Exceptional u n J.natAbs)
    (e : A^2 = (u^J)^2) (f : X^2 = (EPI.Period.xi u)^2) :
    NoResonance n A X := by
  rcases le_total 0 J with h|h
  · exact no_resonance p o l g (by rw [e,← zpow_natCast u J.natAbs,Int.natAbs_of_nonneg h]) f
  have d : J = -(J.natAbs : ℤ) := by omega
  have v : EPI.Period.Aperiodic u⁻¹ := by
    intro m hm y
    rw [inv_pow,inv_eq_one] at y
    exact o m hm y
  have t : ¬ EPI.Period.Exceptional u⁻¹ n J.natAbs := by
    rintro ⟨B,a,b,k⟩
    exact g ⟨B,a,b,by simpa only [inv_inv] using k.inverse⟩
  refine no_resonance (inv_ne_zero p) v l t ?_ ?_
  · rw [e,inv_pow,← zpow_natCast u J.natAbs,← zpow_neg,← d]
  · rw [f,EPI.Period.xi,EPI.Period.xi,inv_inv,add_comm]

theorem actual_nonresonance_abs {d m : ℤ} (σ : Fin 9 → Fin 9) {A X : Fld}
    (hJ : 3 ≤ |EPI.Tail.linearJ d m (n:ℤ)|)
    (hc : ¬ EPI.Period.Bad w d m (n:ℤ))
    (ha : A^2 = scalar ((d,fun _ => m):Div) n σ ^2)
    (hx : X^2 = traceParam^2) :
    NoResonance n A X := by
  rw [actual_equal_scalar_linearJ] at ha
  rw [abs_eq_max_neg] at hJ
  apply no_resonance_abs w_ne actual_model_period_order (J:=EPI.Tail.linearJ d m n) _ _ ha hx
  · omega
  · simpa only [EPI.Period.Bad,Int.toNat_natCast] using hc
end

section
/-! The single-choice determinant test with both signs and no restriction on the parity of a. -/
variable {d m a : ℤ} {n : ℕ} {z : ℝ}

theorem both_of_absolute
    (g : Tests a (numbers ((d,fun _ => m):Div)).x n z)
    (h : EPI.Period.ShortRange d m ((n+1:ℕ):ℤ)) :
    Both ((d,fun _ => m):Div) a n z := by
  have c := (actual_model_clean_iff d m ((n+1:ℕ):ℤ)).mpr (Marked.place.bounded h)
  intro σ A B X hA hB hX
  have i : (n:ℤ) = ((n+1:ℕ):ℤ)-1 := by omega
  have j : B^2 = scalar ((d,fun _ => m):Div) ((n+1:ℕ):ℤ) σ ^2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using hB
  obtain ⟨u,u₀,u₁,v⟩ := actual_nonresonance_abs σ (h n (Or.inl i)).1 (c n (Or.inl i)) hA hX
  obtain ⟨u',u₀',u₁',v'⟩ := actual_nonresonance_abs σ
    (h _ (Or.inr rfl)).1 (c _ (Or.inr rfl)) j hX
  exact ⟨actual_limiting_det_finite g.squares.small (by omega) u u₀ u₁ v,
    actual_limiting_det_finite g.squares.large (by omega) u' u₀' u₁' v'⟩
end

section
/-! The separated pair proves both determinants for the same choice of powers. -/
variable {d m a : ℤ} {n : ℕ} {z : ℝ}
variable {a' : ℤ} {n' : ℕ} {z' : ℝ}

theorem both_of_two
    (g : Tests a (numbers ((d,fun _ => m):Div)).x n z)
    (g' : Tests a' (numbers ((d,fun _ => m):Div)).x n' z')
    (p : EPI.Tail.Span d m ((n+1:ℕ):ℤ))
    (q : EPI.Tail.Span d m ((n'+1:ℕ):ℤ))
    (l : 2 ≤ |(n:ℤ)-n'|) (h : |(n:ℤ)-n'| ≤ 4999) :
    Both ((d,fun _ => m):Div) a n z ∨ Both ((d,fun _ => m):Div) a' n' z' := by
  have t := Marked.place.choice_4999 p q (by simpa only [Nat.cast_add_one,add_sub_add_right_eq_sub]
    using l) (by simpa only [Nat.cast_add_one,add_sub_add_right_eq_sub] using h)
  exact t.imp (actual_equal_Both_of_span g p) (actual_equal_Both_of_span g' q)
end

section
/-! Literal hypotheses on the speed, powers and loss, with the automatic height bound. -/
variable {a x : ℤ} {n : ℕ} {z : ℝ}

/-- Use b = n+1 throughout. The printed loss uses the sum of the b
floors, and the input has no evenness or denominator condition. -/
structure EffectiveInput (a x : ℤ) (n : ℕ) (z : ℝ) : Prop where
  b : 0 < n
  pos : 0 < z
  speed : z ≤ 1/2
  gap : 1 < (a:ℝ)-z*(n+1)
  low : 0 ≤ loss a x (n+1) z
  high : loss a x (n+1) z ≤ (n+1:ℤ)-a-x

theorem EffectiveInput.tests (h : EffectiveInput a x n z) : Tests a x n z :=
  ⟨h.pos.le,h.speed,by linarith only [h.gap],h.low,h.high⟩

theorem EffectiveInput.power (h : EffectiveInput a x n z) : 2 ≤ a := by
  have e := mul_nonneg h.pos.le (show (0:ℝ) ≤ n+1 by positivity)
  have g : (1:ℝ) < a := by linarith only [e,h.gap]
  exact Int.add_one_le_of_lt (by exact_mod_cast g : (1:ℤ) < a)

/-- The larger balanced system dominates the required rows at both
ends. Thus the smaller scalar degree is already at least three as
soon as x is nonnegative. -/
theorem EffectiveInput.degree (h : EffectiveInput a x n z) : 3 ≤ (n:ℤ)-2*x := by
  have p := h.tests.squares
  have u := rows_large (o:=0) (n:=n+1) h.pos.le (by simpa using h.tests.gap)
  have l := (u 0 (by omega)).trans (p.add 0 (by omega))
  have r := (u (n+1-0) (by omega)).trans (p.add _ (by omega))
  have t := p.large.comp 0 (by omega)
  omega
end

end
end EPI.Elliptic
