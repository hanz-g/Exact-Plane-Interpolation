import EPIEllipticBinaryTwoPolynomials

/-! Adding any base multiple of the distinguished section to the companion gives another local change. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₀" => PowerSeries S
local notation "B₁" => PowerSeries (PowerSeries S)
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


def companionScale (δ : B₀) (G : B₁) : B₁ := 1 + C δ * G

theorem companionScale_at (p : LocalChange M G) : constantCoeff (constantCoeff (companionScale δ G)) = 1 := by
  simp only [companionScale,map_add,map_one,map_mul,p.origin,mul_zero,add_zero]

theorem companionScale_unit (p : LocalChange M G) : IsUnit (companionScale δ G) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff,companionScale_at δ p]
  exact isUnit_one

def newRatio (p : LocalChange M G) : B₁ :=
  G * Units.val ((companionScale_unit δ p).unit⁻¹)

theorem restore_ratio (p : LocalChange M G) : newRatio δ p * companionScale δ G = G := by
  rw [newRatio,mul_assoc,(companionScale_unit δ p).val_inv_mul, mul_one]

theorem change_companion (p : LocalChange M G) (n : ℕ) :
    LocalChange (M * companionScale δ G ^ n) (newRatio δ p) := by
  have l : constantCoeff (constantCoeff (newRatio δ p)) = 0 := by
    rw [newRatio,map_mul,map_mul,p.origin,zero_mul]
  refine ⟨l,?_,?_⟩
  · have h := congrArg (fun z : B₁ => constantCoeff (coeff 1 z)) (restore_ratio δ p)
    rw [coeff_one_mul,map_add,map_mul,map_mul,l,mul_zero,add_zero,companionScale_at δ p,mul_one] at h
    rw [h]
    exact p.tangent
  rw [map_mul,map_pow,map_mul,map_pow,companionScale_at δ p,one_pow,mul_one]
  exact p.unit

end
end EPI.Elliptic.Binary
