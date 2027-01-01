import EPIEllipticBinaryFibreRows

/-! Summing the fibre frequencies first separates every row into a linear combination of the same n+1 base waves. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}


def moment (N : ℤ) (P : L₀ˣ) (v : ℤ) (k : ℕ) :=
  P.val ^ (v+N) * (((v+N:ℤ):L₀)^k/k.factorial)

def Expansion (N : ℤ) (P : L₀ˣ) (A : Fin (n+1) → ℤ → L₀)
    (U : Fin (n+1) → PowerSeries L₀) : Prop :=
  ∀ i k, HasSum (fun v => moment N P v k * A i v) (coeff k (U i))

theorem inner (p : 0 < t) (P : L₀ˣ) (ξ : P₀) (N : ℤ)
    (A : Fin (n+1) → ℤ → L₀) (v : ℤ) (j k : ℕ) :
    HasSum (fun d => coeff k (coeff j
      (fourierMode N P (includePS K ξ) (pack t A) (v,d))))
      (∑ i, moment N P v k * A i v * coeff j (basisTerm ξ t i)) := by
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  apply ((row_sum ξ p A v j).mul_left _).congr_fun
  intro d
  rw [characterCoeff,moment]
  dsimp
  ring

theorem outer (p : 0 < t)
    (s : Represents n N P (includePS K ξ) (pack t A) Y) (j : ℕ) (e : j ≤ n) (k : ℕ) :
    HasSum (fun v => ∑ i, moment N P v k * A i v * coeff j (basisTerm ξ t i))
      (coeff k (coeff j Y)) :=
  (s j e k).prod_fiberwise fun v => inner p P ξ N A v j k

end
end EPI.Elliptic.Binary
