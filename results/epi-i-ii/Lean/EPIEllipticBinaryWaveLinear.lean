import EPIEllipticBinaryGermFaithful

/-! All Taylor coordinates together embed the full period space at any integral unit. -/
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
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)

include q p e in
theorem wave_hasSum (x : waves n h N (point L)) :
    Expansion N (point P) x.val (wave N (point P) x.val) :=
  Base.all_moments q p e x.property P

def waveLinear (q : 0 < h) (p : 0 < n) (e : 2*N = n+h) (L P : P₀ˣ) : waves n h N (point L) →ₗ[L₀] (Fin (n+1) → L₁) where
  toFun x := wave N (point P) x.val
  map_add' x y := by
    funext i
    apply PowerSeries.ext
    intro k
    rw [Pi.add_apply,map_add]
    exact (wave_hasSum q p e L P (x+y) i k).unique
      (((wave_hasSum q p e L P x i k).add (wave_hasSum q p e L P y i k)).congr_fun
        (fun d => (mul_add _ _ _)))
  map_smul' c x := by
    funext i
    apply PowerSeries.ext
    intro k
    rw [Pi.smul_apply,RingHom.id_apply,map_smul,smul_eq_mul]
    exact (wave_hasSum q p e L P (c • x) i k).unique
      (((wave_hasSum q p e L P x i k).mul_left c).congr_fun
        (fun d => mul_left_comm _ _ _))

theorem wave_injective [CharZero K] : Function.Injective (waveLinear q p e L P) := by
  intro x y hxy
  have a := wave_hasSum q p e L P x
  change wave N (point P) x.val = wave N (point P) y.val at hxy
  rw [hxy] at a
  exact Subtype.ext (a.unique (wave_hasSum q p e L P y))

end
end EPI.Elliptic.Binary
