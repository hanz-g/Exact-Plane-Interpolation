import EPIWeightedBinaryNecessary

/-! The deepest adjacent drop is necessary in characteristic zero. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j p : ℕ} {m : ℕ → ℤ}
    {a b c d : PowerSeries K}

variable [CharZero K]

theorem Preserves.adjacent (h : Preserves n m a b c d)
    (u : IsUnit (a*d-b*c)) (t : (m n).toNat < (m 0).toNat)
    (hi : i < n) (l : p+(m (i+1)).toNat ≤ (m i).toNat) : X^p ∣ b := by
  have v := h.origin t
  have w := u.map (constantCoeff (R:=K))
  rw [map_sub,map_mul,map_mul,v,zero_mul,sub_zero,isUnit_iff_ne_zero] at w
  have f := h.entry (i:=i) (j:=i+1) hi.le hi l
  obtain ⟨y,q⟩ := binary_below (binaryLine c d^(n-(i+1))) a b i
  rw [q] at f
  suffices g : IsUnit ((↑(i+1:ℕ):PowerSeries K) *
      constantCoeff (binaryLine c d^(n-(i+1))) * a^i + b*y) from g.dvd_mul_right.mp f
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  have t₁ := left_ne_zero_of_mul w
  have t₂ := right_ne_zero_of_mul w
  simp only [binaryLine,map_add,map_mul,map_pow,map_natCast,constantCoeff_X,
    zero_mul,zero_add,constantCoeff_C,v,add_zero]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i)
    (pow_ne_zero _ t₂)) (pow_ne_zero _ t₁)

theorem Steps.sharp (s : Steps p n m) (u : IsUnit (a*d-b*c)) (hp : 0 < p)
    (t : (m n).toNat < (m 0).toNat)
    (hi : i < n) (l : p+(m (i+1)).toNat ≤ (m i).toNat) :
    Preserves n m a b c d ↔ X^p ∣ b :=
  ⟨fun h => h.adjacent u t hi l,fun g x => ((s.change hp u g) x).mpr⟩

end
end EPI.Elliptic
