import EPIEllipticBinaryStripUniqueness

/-! The period-strip coordinates classify all sections, with no balanced window assumption. -/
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

def initial (n : ℕ) (h N : ℤ) (R : L₀ˣ) : waves n h N R →ₗ[L₀] (Entry n h N → L₀) where
  toFun x p := x.val p.val.1 p.val.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem initial_bijective (q : 0 < h) (e : 2*N = n+h) (R : L₀ˣ) :
    Function.Bijective (initial n h N R) := by
  constructor
  · intro x y a
    exact Subtype.ext (Base.strip_ext q x.property y.property (congrFun a))
  exact fun x => ⟨⟨_,propagate_base q e R x⟩,funext (propagate_in q R x)⟩

def stripEquiv (q : 0 < h) (e : 2*N = n+h) (R : L₀ˣ) :
    waves n h N R ≃ₗ[L₀] (Entry n h N → L₀) :=
  LinearEquiv.ofBijective _ (initial_bijective q e R)

theorem Base.coefficient (q : 0 < h) (e : 2*N = n+h) (a : Base h N R A) :
    A = propagate q R (initial n h N R ⟨A,a⟩) := by
  apply Base.strip_ext q a (propagate_base q e R _)
  exact fun p => (propagate_in q R (initial n h N R ⟨A,a⟩) p).symm

end
end EPI.Elliptic.Binary
