import EPIEllipticBinaryFactors

/-! The n-th power of a primitive fibre series, with its companion at the other parity. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


def pwr (K : Type*) [Field K] (t : ℕ) (a : ℤ) : ℕ → ℤ → PowerSeries K
  | 0 => spike K
  | n+1 => conv (pwr K t a n) (atom K t a)

theorem power_coupled (q : 0 < t) (a : ℤ) (n : ℕ) :
    Coupled t n (n*a) (pwr K t a n) (pwr K t (1-a) n) := by
  induction n with
  | zero => simpa only [pwr,Nat.cast_zero,zero_mul] using (one_coupled (K:=K) t)
  | succ n h =>
    rw [Nat.cast_succ,add_mul,one_mul,pwr,pwr]
    exact h.mul (atom_coupled q a)

theorem fibre_pwr [CharZero K] (ξ : P₀) (q : 0 < t) (a : ℤ) (n : ℕ) :
    fibre ξ (pwr K t a n) = fibre ξ (atom K t a) ^ n := by
  induction n with
  | zero => rw [pwr,pow_zero,spike_value]
  | succ n h =>
    rw [pwr,fibre_mul _ (power_coupled q a n).decay (atom_decay q _) (atom_even _ _),
      h,pow_succ]

end
end EPI.Elliptic.Binary
