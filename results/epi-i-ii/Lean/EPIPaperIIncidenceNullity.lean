import EPIPaperICutPredecessorKernel
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A dimension identity for simultaneous linear lifting. Only
the source and the space of auxiliary variables are finite. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open LinearMap Module
variable {K X Y F G : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup F] [Module K F]
  [AddCommGroup G] [Module K G]

def difference (f : X →ₗ[K] F) (g : Y →ₗ[K] F) : X × Y →ₗ[K] F :=
  f.comp (fst K X Y) - g.comp (snd K X Y)

theorem lifting_dimension (f : X →ₗ[K] F) (g : Y →ₗ[K] F)
    [FiniteDimensional K X] [FiniteDimensional K Y] :
    finrank K (ker (difference f g)) =
      finrank K ((range g).comap f) + finrank K (ker g) := by
  let S := ker (difference f g)
  let π := (fst K X Y).domRestrict S
  have mem (z : X × Y) : z ∈ S ↔ f z.1 = g z.2 := by
    exact mem_ker.trans sub_eq_zero
  have hπ : range π = (range g).comap f := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val.2,((mem z.val).mp z.property).symm⟩
    · rintro ⟨y,e⟩
      exact ⟨⟨(x,y),(mem _).mpr e.symm⟩,rfl⟩
  let j : ker g →ₗ[K] S :=
    ((inr K X Y).comp (ker g).subtype).codRestrict _ fun y =>
      (mem _).mpr ((map_zero f).trans (mem_ker.mp y.property).symm)
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (congrArg (fun z : S => z.val.2) h)
  have kj : ker π = range j := by
    ext z
    constructor
    · intro h
      have e : z.val.1 = 0 := h
      have hy : z.val.2 ∈ ker g := by
        rw [mem_ker,← (mem z.val).mp z.property,e,map_zero]
      exact ⟨⟨z.val.2,hy⟩,Subtype.ext (Prod.ext e.symm rfl)⟩
    · rintro ⟨y,rfl⟩
      exact mem_ker.mpr rfl
  have h := π.finrank_range_add_finrank_ker
  rw [hπ,kj,finrank_range_of_inj hj] at h
  exact h.symm

theorem kernel_product (f : X →ₗ[K] F) (g : Y →ₗ[K] G)
    [FiniteDimensional K X] [FiniteDimensional K Y] :
    finrank K (ker (f.prodMap g)) = finrank K (ker f) + finrank K (ker g) := by
  let e : ker (f.prodMap g) ≃ₗ[K] (ker f × ker g) :=
    { toFun := fun z => (⟨z.val.1,congrArg Prod.fst (mem_ker.mp z.property)⟩,
        ⟨z.val.2,congrArg Prod.snd (mem_ker.mp z.property)⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),mem_ker.mpr (Prod.ext (mem_ker.mp z.1.property)
        (mem_ker.mp z.2.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (Module.finrank_prod ..)

end
end EPI.Incidence.Coble.TwoWeights
