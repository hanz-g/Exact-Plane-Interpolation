import EPIPaperIPencilZeros

/-! The section space of the degree-three summand is framed at Q. The degree-four summand is framed by its three jets at P. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

abbrev Plane (K : Type*) := K × K
abbrev Triple (K : Type*) := K × K × K
abbrev Twist (K : Type*) := Plane K × Triple K

def times (r : Triple K) : Triple K →ₗ[K] Triple K where
  toFun a := (r.1 * a.1, r.1 * a.2.1 + r.2.1 * a.1,
    r.1 * a.2.2 + r.2.1 * a.2.1 + r.2.2 * a.1)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' t a := by ext <;> simp <;> ring

variable (A : Plane K →ₗ[K] Triple K) (r : Triple K)

def projected : Twist K →ₗ[K] Triple K :=
  snd K _ _ - ((times r).comp A).comp (fst K _ _)

def lift : Plane K →ₗ[K] Twist K := LinearMap.id.prod ((times r).comp A)

theorem lift_pair (a : Plane K) : lift A r a = (a,times r (A a)) := rfl

theorem projected_apply (w : Twist K) : projected A r w = w.2 - times r (A w.1) := rfl

theorem onto : Function.Surjective (projected A r) := by
  intro y
  exact ⟨(0,y),by simp [projected_apply]⟩

theorem mem_projected (w : Twist K) :
    w ∈ ker (projected A r) ↔ w = lift A r w.1 := by
  rw [LinearMap.mem_ker,projected_apply,sub_eq_zero,lift_pair]
  exact ⟨fun e => Prod.ext rfl e,fun e => congrArg Prod.snd e⟩

def graph : Plane K ≃ₗ[K] ker (projected A r) where
  toFun a := ⟨lift A r a,(mem_projected _ _ _).mpr rfl⟩
  invFun a := a.val.1
  left_inv _ := rfl
  right_inv a := Subtype.ext ((mem_projected _ _ _).mp a.property).symm
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' t a := Subtype.ext (map_smul _ t a)

theorem twisted_rank : finrank K (ker (projected A r)) = 2 := by
  rw [← (graph A r).finrank_eq]
  simp [Plane,finrank_prod]

end
end EPI.MovingZero
