import EPIEllipticBinaryEdgeReflection

/-! Reflecting twice removes both endpoint signs, including the self-complementary component. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

variable {U : Fin (n+1) → ℤ → K} {c : K}

theorem tied_zero [CharZero K] (e : 2*N = n+2*m)
    (s : ∀ i, Silent N m (U i))
    (cut : ∀ i v, U i v ≠ 0 → v ∈ closedStrip (2*m) N i.val)
    (endpoints : ∀ i, U i.rev m = c * U i (-(m:ℤ))) (g : c^2 ≠ 1) :
    ∀ i v, U i v = 0 := by
  have a := tied_reflection e s cut endpoints
  intro i v
  have h := a i.rev v
  rw [Fin.rev_rev,a i,neg_neg,← mul_assoc,← sq] at h
  exact (mul_eq_zero.mp (show (c^2 - 1) * U i v = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr g)

theorem read_point {r : ℤ} {x : L₀} (u : P₀ˣ) (b : x ≠ 0 → r ≤ x.order) :
    readCoeff K r ((point u).val * x) = constantCoeff u.val * readCoeff K r x := by
  by_cases y : x = 0
  · rw [y,mul_zero,map_zero,mul_zero]
  rcases (b y).eq_or_lt with t|t
  · have z := HahnSeries.coeff_mul_order_add_order (point u).val x
    rw [HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_eq,order_point,zero_add] at z
    have u0 : (point u).val.coeff 0 = constantCoeff u.val := by
      change (HahnSeries.ofPowerSeries ℤ K u.val).coeff 0 = _
      rw [PowerSeries.coeff_coe]
      simp
    rw [u0] at z
    rw [t]
    exact z
  have a : r < ((point u).val * x).order := by
    rw [HahnSeries.order_mul (point u).ne_zero y,order_point,zero_add]
    exact t
  change ((point u).val * x).coeff r = _ * x.coeff r
  rw [HahnSeries.coeff_eq_zero_of_lt_order a,HahnSeries.coeff_eq_zero_of_lt_order t,mul_zero]

end
end EPI.Elliptic.Binary
