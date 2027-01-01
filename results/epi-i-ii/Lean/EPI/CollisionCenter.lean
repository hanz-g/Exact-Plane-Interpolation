import EPI.CollisionParam

/-! One finite group of moving points and the fixed equations of the ambient linear system. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

variable {U : Type*} [AddCommGroup U] [Module K U]

def stationary (C : V →ₗ[K] U) (E : ℕ → V →ₗ[K] Z) (d : ℕ) : V →ₗ[K] U × Z :=
  (if d = 0 then C else 0).prod (E d)

theorem product_series (A : ℕ → V →ₗ[K] U) (B : ℕ → V →ₗ[K] Z)
    (x : V) (c : U × Z →ₗ[K] K) :
    rowSeries (fun d => (A d).prod (B d)) x c =
      rowSeries A x (c.comp (inl K U Z)) + rowSeries B x (c.comp (inr K U Z)) := by
  ext d
  rw [map_add,row_coeff,row_coeff,row_coeff,comp_apply,comp_apply,← map_add]
  simp

theorem product_zero [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    (A : ℕ → V →ₗ[K] U) (B : ℕ → V →ₗ[K] Z) (u : Fin (finrank K V) → L) :
    genericMap L (fun d => (A d).prod (B d)) u = 0 ↔
      genericMap L A u = 0 ∧ genericMap L B u = 0 := by
  constructor
  · intro h
    exact ⟨funext fun c => congrFun h (c.comp (fst K U Z)),
      funext fun c => congrFun h (c.comp (snd K U Z))⟩
  · rintro ⟨ha,hb⟩
    funext c
    rw [generic_apply]
    simp only [product_series,map_add,add_mul,Finset.sum_add_distrib,← generic_apply,ha,hb,
      Pi.zero_apply,zero_add]

structure Center (K V Z : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z]
    [Module K Z] where
  outer : ∀ j, V →ₗ[K] Layer K j
  jets : ∀ j, Layer K j →ₗ[K] Z
  cut : ℕ
  full : previous jets cut = ⊤
  basis : Split jets
  scale : Scale K

namespace Center
variable (c : Center K V Z)

abbrev Target := Rows c.jets c.cut

def raw := c.scale.series (collisionSeries c.outer c.jets)
def matrix := c.scale.series (c.basis.reduced c.outer c.cut)

theorem central (x : V) : x ∈ ker (c.matrix 0) ↔
    ∀ j < c.cut, c.outer j x ∈ symbolKernel c.jets j := by
  rw [matrix,Scale.constant,c.basis.special]

theorem first : c.matrix 1 = c.scale.speed • c.basis.reduced c.outer c.cut 1 :=
  c.scale.linear _

theorem kernel_eq [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L] :
    ker (genericMap L c.raw) = ker (genericMap L c.matrix) :=
  c.basis.scaled_kernel L _ c.scale c.full

theorem target_rank [FiniteDimensional K Z] : finrank K c.Target = finrank K Z := by
  exact (rows_rank c.jets c.cut).trans (by rw [c.full,finrank_top])

end Center

end
end EPI.Collision
