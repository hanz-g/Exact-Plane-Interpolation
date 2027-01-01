import EPIEllipticBinaryFiniteWeight

/-! Only the residue and the reflected column influence the nonintegral part of a solution. -/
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

def offset (x : Entry n h N → L₀) (p : Grid n h) :=
  (parameter K).val ^ (-((n:ℤ)*p.2.val^2)) * fill x p

theorem regular_factor (q : 0 < h) (L : P₀ˣ) (x : Entry n h N → L₀) (i : Fin (n+1)) (v : ℤ) :
    propagate q (point L) x i v =
      includePS K (regular n N L i v h) * offset x (slot q i v) := by
  have e : (↑(slot q i v).2.val : ℤ) = v%h := Int.toNat_of_nonneg (Int.emod_nonneg _ q.ne')
  have l : includePS K (L^(v/h)).val = (point L).val^(v/h) := by
    rw [← Units.val_zpow_eq_zpow_val,point,← map_zpow]
    rfl
  rw [propagate,regular,atom,show v-((i.val:ℤ)-N) = v+N-i.val by ring]
  split
  · rw [map_mul,gaussian,l,offset,e,jump,mul_sub,sub_eq_add_neg,zpow_add₀ (parameter K).ne_zero]
    ring
  rw [zero_mul,map_zero,zero_mul]

end
end EPI.Elliptic.Binary
