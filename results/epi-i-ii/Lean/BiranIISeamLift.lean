import BiranIIContraction
import BiranIIBinary

/-! Exact identification of the special kernel with the pair of matching traces.
    Only the inner trace moves. The coefficients below the seam can be
    reparametrized arbitrarily by a degree-preserving coordinate change. -/
namespace BiranII
open Module LinearMap Filter
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z] {k : ℕ}

def topTrace (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z) :
    ker (A.coprod B) →ₗ[K] Layer K k :=
  (snd K _ _).domRestrict (ker (A.coprod B))

def tangentMatch (U : V →ₗ[K] Lower K k) (H : V →ₗ[K] Layer K k)
    (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    (g : Layer K k ≃ₗ[K] Layer K k) :=
  seam (H.domRestrict (ker U)) (g.toLinearMap.comp (topTrace A B))

theorem special_test (U : V →ₗ[K] Lower K k) (H : V →ₗ[K] Layer K k)
    (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    (g : Layer K k ≃ₗ[K] Layer K k) (j : Lower K k ≃ₗ[K] Lower K k)
    (W : K → V →ₗ[K] Z) (hW : ∀ x, W 0 x = B (g.symm (H x))) (x : V) (y : Lower K k) :
    (x,y) ∈ ker (separate U (A.comp j.toLinearMap) W 0) ↔
      x ∈ ker U ∧ (j y,g.symm (H x)) ∈ ker (A.coprod B) := by
  simp only [LinearMap.mem_ker, separate_eval, up_zero, sub_zero, hW, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, comp_apply,
    LinearEquiv.coe_toLinearMap, coprod_apply]
  rw [add_comm]

def special_equiv (U : V →ₗ[K] Lower K k) (H : V →ₗ[K] Layer K k)
    (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    (g : Layer K k ≃ₗ[K] Layer K k) (j : Lower K k ≃ₗ[K] Lower K k)
    (W : K → V →ₗ[K] Z) (hW : ∀ x, W 0 x = B (g.symm (H x))) :
    ker (separate U (A.comp j.toLinearMap) W 0) ≃ₗ[K] tangentMatch U H A B g where
  toFun p := by
    have c := (special_test U H A B g j W hW p.val.1 p.val.2).mp p.property
    refine ⟨(⟨p.val.1,c.1⟩,⟨(j p.val.2,g.symm (H p.val.1)),c.2⟩),?_⟩
    apply (mem_seam _ _ _ _).mpr
    exact (g.apply_symm_apply _).symm
  invFun p := by
    refine ⟨(p.val.1.val,j.symm p.val.2.val.1),?_⟩
    have c : H p.val.1.val = g p.val.2.val.2 :=
      (mem_seam _ _ p.val.1 p.val.2).mp p.property
    rw [special_test U H A B g j W hW, c, g.symm_apply_apply, j.apply_symm_apply]
    exact ⟨p.val.1.property,p.val.2.property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (j.symm_apply_apply _)
  right_inv p := by
    have c : H p.val.1.val = g p.val.2.val.2 :=
      (mem_seam _ _ p.val.1 p.val.2).mp p.property
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext (Prod.ext (j.apply_symm_apply _) ?_))
    change g.symm (H p.val.1.val) = p.val.2.val.2
    rw [c, g.symm_apply_apply]
  map_add' p q := by
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext (Prod.ext (j.map_add _ _) ?_))
    exact (g.symm.toLinearMap.comp H).map_add _ _
  map_smul' a p := by
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext (Prod.ext (j.map_smul a _) ?_))
    exact (g.symm.toLinearMap.comp H).map_smul a _

theorem collision_seam [FiniteDimensional K V]
    (U : V →ₗ[K] Lower K k) (H : V →ₗ[K] Layer K k)
    (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    (g : Layer K k ≃ₗ[K] Layer K k) (j : Lower K k ≃ₗ[K] Lower K k)
    (W : K → V →ₗ[K] Z) (hW : ∀ x, W 0 x = B (g.symm (H x)))
    (h : ∀ x, polyPath (fun u => W u x)) :
    ∀ᶠ u : K in cofinite,
      finrank K (ker (raw U (A.comp j.toLinearMap) W u)) ≤ finrank K (tangentMatch U H A B g) := by
  rw [← (special_equiv U H A B g j W hW).finrank_eq]
  exact collision_bound U _ W h

theorem topTrace_injective (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    (h : Function.Injective A) : Function.Injective (topTrace A B) := by
  intro x y eq
  change x.val.2 = y.val.2 at eq
  have hx : A x.val.1 + B x.val.2 = 0 := LinearMap.mem_ker.mp x.property
  have hy : A y.val.1 + B y.val.2 = 0 := LinearMap.mem_ker.mp y.property
  rw [eq] at hx
  exact Subtype.ext (Prod.ext (h (add_right_cancel (hx.trans hy.symm))) eq)

theorem bubble_dimension [FiniteDimensional K Z]
    (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    (h : Function.Surjective (A.coprod B)) :
    (finrank K (ker (A.coprod B)) : ℤ) = (tri (k+1) : ℤ) - finrank K Z := by
  have e := (A.coprod B).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h, finrank_top, finrank_prod, lower_dimension] at e
  have hu : finrank K (Layer K k) = k+1 := by simp [Layer]
  rw [tri_step]
  omega

end
end BiranII
