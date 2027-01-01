import EPIEllipticBinaryHalfParity

/-! Lift finite moment separation at exactly the common lowest Laurent coefficient. -/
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
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}

theorem separate_at [CharZero K] {s : Finset ℤ} (N r : ℤ) (u : ℤ → L₀)
    (cut : ∀ d, readCoeff K r (u d) ≠ 0 → d ∈ s)
    (z : ∀ k : ℕ, k < s.card → HasSum (fun i : ℤ => ((i+N:ℤ):L₀)^k * u i) 0) :
    ∀ d, readCoeff K r (u d) = 0 := by
  apply on_finset N (fun i => readCoeff K r (u i)) cut
  intro k l
  have t := (z k l).map (readCoeff K r) (read_continuous r)
  rw [map_zero] at t
  apply t.congr_fun
  intro i
  have y := map_zsmul (readCoeff K r) ((i+N)^k) (u i)
  simpa only [Function.comp_apply,zsmul_eq_mul,Int.cast_pow] using y.symm

end
end EPI.Elliptic.Binary
