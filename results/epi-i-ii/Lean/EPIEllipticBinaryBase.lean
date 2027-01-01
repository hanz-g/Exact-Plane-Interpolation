import EPIEllipticBinaryColumns

/-! Only a one-variable vector recurrence is needed, with reversal of the n+1 entries after one period. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}


structure Base (h N : ℤ) (R : (LaurentSeries K)ˣ)
    (A : Fin (n+1) → ℤ → LaurentSeries K) : Prop where
  support : ∀ i v, ¬ Even (v+N-i.val) → A i v = 0
  next : ∀ i v, A i.rev (v+h) =
    R.val * (parameter K).val ^ (h*n*(2*v+h)) * A i v

def pack (t : ℕ) (A : Fin (n+1) → ℤ → LaurentSeries K) (v d : ℤ) : LaurentSeries K :=
  ∑ i, A i v * includePS K (column K t n i d)

theorem term_parity (a : Base h N R A) (p : 0 < t) (i : Fin (n+1)) (v d : ℤ)
    (w : ¬ Even (v+N-d)) : A i v * includePS K (column K t n i d) = 0 := by
  by_cases e : Even (v+N-i.val)
  · rw [(paired p i).parity d (by rw [Int.even_iff] at w e ⊢;omega),map_zero,mul_zero]
  rw [a.support i v e,zero_mul]

theorem packed_parity (a : Base h N R A) (p : 0 < t) (v d : ℤ)
    (w : ¬ Even (v+N-d)) : pack t A v d = 0 :=
  Finset.sum_eq_zero fun i _ => term_parity a p i v d w

theorem packed_swap (p : 0 < t) (v d : ℤ) :
    pack t A v (-d) = pack t A v d :=
  Finset.sum_congr rfl fun i _ => by rw [(paired p i).even]

end
end EPI.Elliptic.Binary
