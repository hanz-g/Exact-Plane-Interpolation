import EPIEllipticBinarySeedValue

/-! At this point the normalized section automatically gives the adapted direction. -/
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
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem seed_adapted [CharZero K] (P : P₀ˣ) (q : 0 < t) :
    Adapted 1 (markedWave P t 0) (markedWave P t 1) (traceAt P) t := by
  obtain ⟨a,b⟩ := seed_value P q
  refine ⟨by simp, ?_, ?_⟩
  · rw [b]
    exact neg_ne_zero.mpr (mul_ne_zero (point P).ne_zero (even_unit q _))
  rw [a,b,Algebra.algebraMap_self_apply,neg_mul,mul_assoc,← map_mul,even_ratio q,
    add_neg_cancel]

end
end EPI.Elliptic.Binary
