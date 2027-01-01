import EPIConormalRepresentatives

/-! Scaling the twisted identity corresponds to an actual automorphism of the quotient. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
    (s : unitLine X ≅ F.functor.obj B)


theorem read_scale {a b : B ⟶ B} {x y : K}
    (h : read s a = x • generator s) (l : read s b = y • generator s)
    (m : x*y=1) : a ≫ b = 𝟙 B := by
  apply (read_bijective s).1
  change read s (a ≫ b) = read s (𝟙 B)
  rw [read_comp,h,read_id]
  let T := cohomologyMapBaseLinear K X (F.functor.map b) 0
  change T (x • generator s) = generator s
  rw [_root_.map_smul,show T (generator s) = y • generator s from l,smul_smul,m,one_smul]

theorem quotient_scale {x : K} (h : x ≠ 0) :
    ∃ a : B ≅ B, read s a.hom = x • generator s := by
  obtain ⟨a,ha⟩ := (read_bijective (M:=B) s).2 (x • generator s)
  obtain ⟨b,hb⟩ := (read_bijective (M:=B) s).2 (x⁻¹ • generator s)
  exact ⟨⟨a,b,read_scale s ha hb (mul_inv_cancel₀ h),
    read_scale s hb ha (inv_mul_cancel₀ h)⟩,ha⟩

end
end EPI.ExtRow
