import EPIActualSiteTensorPureSection

/-! Typed native pure-section additivity and scalar action, directly
through the exact existing native sheafification-unit linear map.
No unfolding of private reducibility-sensitive raw definitions. -/
namespace BiranII.NativePureSectionLinear
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP {X : Scheme.{u}} (M : X.Modules) : PMod X := M.val
private abbrev raw {X : Scheme.{u}} (M N : X.Modules) :=
  MonoidalCategory.tensorObj (C := PMod X) (asP M) (asP N)
private def linear {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :
    (Γ(M,U) ⊗[Γ(X,U)] Γ(N,U)) →ₗ[Γ(X,U)] Γ(siteTensor M N,U) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (raw M N)).app (op U)).hom

theorem actual_native_pure_add_left {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (a b : Γ(M,U)) (c : Γ(N,U)) :
    pureSection M N U (a+b) c = pureSection M N U a c + pureSection M N U b c := by
  let η := linear M N U
  change η ((a+b) ⊗ₜ[Γ(X,U)] c) = η (a ⊗ₜ[Γ(X,U)] c) + η (b ⊗ₜ[Γ(X,U)] c)
  exact (congrArg η (TensorProduct.add_tmul a b c)).trans (map_add η _ _)

theorem actual_native_pure_add_right {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (a : Γ(M,U)) (b c : Γ(N,U)) :
    pureSection M N U a (b+c) = pureSection M N U a b + pureSection M N U a c := by
  let η := linear M N U
  change η (a ⊗ₜ[Γ(X,U)] (b+c)) = η (a ⊗ₜ[Γ(X,U)] b) + η (a ⊗ₜ[Γ(X,U)] c)
  exact (congrArg η (TensorProduct.tmul_add a b c)).trans (map_add η _ _)

theorem actual_native_pure_smul_left {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (r : Γ(X,U)) (a : Γ(M,U)) (b : Γ(N,U)) :
    pureSection M N U (r • a) b = r • pureSection M N U a b := by
  have h := pureSection_smul_smul M N U r (1 : Γ(X,U)) a b
  rw [one_smul,mul_one] at h
  exact h

theorem actual_native_pure_smul_right {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (r : Γ(X,U)) (a : Γ(M,U)) (b : Γ(N,U)) :
    pureSection M N U a (r • b) = r • pureSection M N U a b := by
  have h := pureSection_smul_smul M N U (1 : Γ(X,U)) r a b
  rw [one_smul,one_mul] at h
  exact h

end
end BiranII.NativePureSectionLinear
