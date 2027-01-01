import BiranIILiftTangent

/-! Intrinsic two-dimensional tangent spaces. -/
namespace BiranII
open Module LinearMap
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  (p : A →ₐ[K] K)

def tangent : Submodule K (A →ₗ[K] K) where
  carrier := {δ | pointRule p δ}
  add_mem' := by
    intro D E h g s t
    rw [LinearMap.add_apply,h s t,g s t,LinearMap.add_apply,LinearMap.add_apply]
    ring
  zero_mem' := by intro s t; simp
  smul_mem' := by
    intro c D h s t
    rw [LinearMap.smul_apply,h s t,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring

def tangentPair (x y : A) : tangent p →ₗ[K] K × K where
  toFun δ := (δ.val x,δ.val y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_test (x y : A) (D E : Module.End K A)
    (hD : derivationRule D) (hE : derivationRule E)
    (hx : D x = 1) (hy : D y = 0) (hz : E x = 0) (ht : E y = 1) :
    Function.Surjective (tangentPair p x y) := by
  rintro ⟨a,b⟩
  let X : tangent p := ⟨_,tangent_derivation p D hD⟩
  let Y : tangent p := ⟨_,tangent_derivation p E hE⟩
  refine ⟨a • X + b • Y,?_⟩
  have e : tangentPair p x y X = (1,0) := by
    change (p (D x),p (D y)) = _
    rw [hx,hy,map_one,map_zero]
  have f : tangentPair p x y Y = (0,1) := by
    change (p (E x),p (E y)) = _
    rw [hz,ht,map_zero,map_one]
  rw [map_add,map_smul,map_smul,e,f]
  exact Prod.ext (by change a*1+b*0=a; ring) (by change a*0+b*1=b; ring)

end
end BiranII
