import EPIEllipticBinaryValuation

/-! Coefficientwise inversion transfers all the sums from the two-variable germ to the individual base waves. -/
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
open Matrix


omit [CharZero K] in
theorem recover_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [Field L]
    [TopologicalSpace L] [IsTopologicalRing L] (M : Matrix ι ι L) (u : IsUnit M.det)
    {f : κ → ι → L} {y : ι → L} (a : ∀ j, HasSum (fun v => M.mulVec (f v) j) (y j))
    (i : ι) : HasSum (fun v => f v i) (M⁻¹.mulVec y i) := by
  have h := hasSum_sum (s:=Finset.univ) (fun j _ => (a j).mul_left (M⁻¹ i j))
  apply h.congr_fun
  intro v
  change f v i = M⁻¹.mulVec (M.mulVec (f v)) i
  rw [mulVec_mulVec,nonsing_inv_mul _ u,one_mulVec]

def decode (ξ : P₀) (t n : ℕ) (Y : PowerSeries (PowerSeries L₀))
    (i : Fin (n+1)) : PowerSeries L₀ :=
  PowerSeries.mk fun k => (fibreMatrix ξ t n)⁻¹.mulVec (fun j => coeff k (coeff j Y)) i

theorem expansion (p : 0 < t) (s : Represents n N P (includePS K ξ) (pack t A) Y) :
    Expansion N P A (decode ξ t n Y) := by
  intro i k
  rw [decode,coeff_mk]
  apply recover_sum _ (fibre_unit p ξ n) (f:=fun v i => moment N P v k * A i v)
  intro j
  apply (outer p s j (Nat.le_of_lt_succ j.isLt) k).congr_fun
  intro v
  simp only [Matrix.mulVec,dotProduct,fibreMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm]

end
end EPI.Elliptic.Binary
