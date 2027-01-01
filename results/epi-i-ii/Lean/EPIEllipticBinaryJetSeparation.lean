import EPIEllipticBinaryHalfDetection

/-! Arbitrary staircases containing the half-period rectangle detect the full period space. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct

theorem jets_injective (m : ∀ j ≤ n, (h.toNat/2:ℕ) < l j) :
    Function.Injective (readJet l (waveLinear q p e L P)) := by
  rw [← ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_readJet] at hx
  apply Subtype.ext
  exact half_detection q p e x.property (wave_hasSum q p e L P x)
    (fun i k a => hx i k ((by exact_mod_cast a : (k:ℤ) ≤ (↑(h.toNat/2:ℕ):ℤ)).trans_lt
      (m i.val (by omega))))

theorem jets_dimension (m : ∀ j ≤ n, (h.toNat/2:ℕ) < l j) :
    2 * finrank L₀ (range (readJet l (waveLinear q p e L P))) = (n+1)*h.toNat := by
  rw [← (LinearEquiv.ofInjective _ (jets_injective q p e L P m)).finrank_eq]
  exact (base_dimension q e (point L)).2

end
end EPI.Elliptic.Binary
