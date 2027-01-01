import EPIPaperICommonChainCharacterSlots

/-! I, §7.1. Signed powers of both parameters and sharp decoding of divisibility after ramified substitution, for arbitrary integer levels. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! Convert the strict inequality for a ramified exponent into its exact unramified coefficient index, including negative levels. -/
variable {m r : ℕ} {H z : ℤ}
open PowerSeries

theorem index_below (hr : r < m) (i : ℕ) :
    m * i < ((m:ℤ)*z - r).toNat ↔ i < z.toNat := by
  have hm : (0:ℤ) < m := by omega
  have hr' : (r:ℤ) < m := by omega
  have a : m * i < ((m:ℤ)*z - r).toNat ↔ (m:ℤ)*i < (m:ℤ)*z - r := by
    rw [← Nat.cast_mul (α:=ℤ)]
    omega
  rw [a]
  constructor
  · intro h
    have e : (i:ℤ) < z := (mul_lt_mul_iff_right₀ hm).mp (by omega)
    omega
  · intro h
    have b : (i:ℤ) + 1 ≤ z := by omega
    have c := mul_le_mul_of_nonneg_left b hm.le
    rw [mul_add,mul_one] at c
    omega
end

section
/-! A section pulled back through the m-fold parameter map passes the strict regularity test exactly at the rounded coarse pole. -/
variable {m r : ℕ} {H z : ℤ}
open PowerSeries

theorem expand_threshold (hm : m ≠ 0) (hr : r < m) (f : PowerSeries K) :
    X^((m:ℤ)*z-r).toNat ∣ expand m hm f ↔ X^z.toNat ∣ f := by
  rw [X_pow_dvd_iff,X_pow_dvd_iff]
  constructor
  · intro h i hi
    have a := h (m*i) ((index_below hr i).mpr hi)
    rwa [coeff_expand_mul] at a
  · intro h i hi
    by_cases e : m ∣ i
    · obtain ⟨j,rfl⟩ := e
      rw [coeff_expand_mul]
      exact h j ((index_below hr j).mp hi)
    · exact coeff_expand_of_not_dvd m hm f e

def RegularAt (m : ℕ) (hm : m ≠ 0) (q H : ℤ) (f : PowerSeries K) : Prop :=
  X^((m:ℤ)*H-q).toNat ∣ expand m hm f

theorem regularAt_iff (hm : m ≠ 0) (hr : r < m) {q : ℤ}
    (u : q - (m:ℤ)*z = r) (f : PowerSeries K) :
    RegularAt m hm q H f ↔ X^(H-z).toNat ∣ f := by
  unfold RegularAt
  rw [show (m:ℤ)*H-q = m*(H-z)-r by rw [mul_sub];omega,expand_threshold hm hr]
end

section
/-! Represent division by a signed power of the parameter without passing to Laurent series. This works for the zero section as well. -/
variable {m r : ℕ} {H z : ℤ}
open PowerSeries
variable {f g : PowerSeries K}

def Shift (z : ℤ) (f g : PowerSeries K) : Prop :=
  X^z.toNat * g = X^(-z).toNat * f

theorem Shift.unique {g' : PowerSeries K} (h : Shift z f g) (h' : Shift z f g') :
    g = g' :=
  mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) (h.trans h'.symm)

theorem shift_exists : (∃! g, Shift z f g) ↔ X^z.toNat ∣ f := by
  constructor
  · rintro ⟨g,h,_⟩
    by_cases t : 0 ≤ z
    · have u : (-z).toNat = 0 := by omega
      exact ⟨g,by simpa only [u,pow_zero,one_mul] using h.symm⟩
    · rw [show z.toNat = 0 by omega,pow_zero]; exact one_dvd _
  · rintro ⟨g,h⟩
    have q : Shift z f (X^(-z).toNat * g) := by
      rw [Shift,h,mul_left_comm]
    exact ⟨_,q,fun _ e => e.unique q⟩

theorem shift_powers (m r : ℕ) (z : ℤ) :
    ((m:ℤ)*z-r).toNat + r + m*(-z).toNat =
      (-((m:ℤ)*z-r)).toNat + m*z.toNat := by
  have hx : (z.toNat : ℤ) = z + (-z).toNat := by omega
  have eq := congrArg (fun x : ℤ => (m:ℤ)*x) hx
  change (m:ℤ)*z.toNat = m*(z+(-z).toNat) at eq
  rw [mul_add] at eq
  apply Int.ofNat_inj.mp
  push_cast
  omega
end

section
/-! The actual coefficient in the regular frame is the ramified substitution of the decoded coarse coefficient times the prescribed character prefix. -/
variable {m r : ℕ} {H z : ℤ}
open PowerSeries
variable {f g : PowerSeries K}

theorem shift_power_transfer {a b c d : ℕ} (p : c + b = d + a)
    (e : X^a * g = X^b * f) : X^c * g = X^d * f := by
  apply mul_left_cancel₀ (pow_ne_zero b (PowerSeries.X_ne_zero (R:=K)))
  calc
    _ = X^(c+b) * g := by rw [pow_add,mul_left_comm,← mul_assoc]
    _ = X^d * (X^a * g) := by rw [p,pow_add,mul_assoc]
    _ = _ := by rw [e,mul_left_comm]

theorem Shift.regular (h : Shift z f g) (hm : m ≠ 0) (r : ℕ) :
    Shift ((m:ℤ)*z-r) (expand m hm f) (EPI.Incidence.Coble.TwistedNode.regular hm r g) := by
  have e := congrArg (expand m hm) (show X^z.toNat * g = X^(-z).toNat * f from h)
  rw [map_mul,map_mul,map_pow,map_pow,expand_X,← pow_mul,← pow_mul] at e
  rw [Shift,EPI.Incidence.Coble.TwistedNode.regular,← mul_assoc,← pow_add]
  exact shift_power_transfer (shift_powers m r z) e
end

end
end EPI.FastChain
