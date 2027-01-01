import EPIPaperICommonNormalDirectionsTangentMap094
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! I, 2.6. Comparing functionals via stalks and a cyclic generator. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Functionals at a point and evaluation of representatives. -/
open Opposite
variable (M : X.Modules) (x : X)

def dualAt [M.IsFinitePresentation] :
    (functional M).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
  let N : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : (functional M).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x) :=
    M.ihomStalkEquiv (SheafOfModules.unit X.ringCatSheaf) x
  let u : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
    unitStalkLinearEquiv x
  exact e.trans u.symm.congrRight

theorem dualAt_germ [M.IsFinitePresentation] (U : X.Opens)
    (hx : x ∈ U) (φ : Γ(functional M, U)) (z : Γ(M,U)) :
    dualAt M x ((functional M).presheaf.germ U x hx φ) (M.presheaf.germ U x hx z) =
      X.presheaf.germ U x hx (value M φ z) := by
  let N := SheafOfModules.unit X.ringCatSheaf
  have e := M.ihomStalkComparison_germ_apply N x U hx φ U (𝟙 U) hx z
  have f := M.ihom_ev_app_tmul N U z φ
  refine (congrArg (unitStalkLinearEquiv x).symm e).trans ?_
  rw [← f]
  exact unitStalkLinearEquiv_symm_germ x U hx (value M φ z)
end

section
/-! Paper I, Proposition 2.6. Comparing normal vector germs using one local equation. -/
variable (M : X.Modules) [M.IsFinitePresentation] [M.IsQuasicoherent]
  {U : X.Opens} (hU : IsAffineOpen U) (z : Γ(M,U))
  (hz : Submodule.span Γ(X,U) {z} = ⊤)

include hU hz

/-- For a cyclic module on an affine open it suffices to compare
the values of two functionals on the given generator at the point. -/
theorem germ_ext (x : U) (φ ψ : Γ(functional M,U))
    (h : X.presheaf.germ U x x.property (value M φ z) = X.presheaf.germ U x x.property (value M ψ z)) :
    (functional M).presheaf.germ U x x.property φ = (functional M).presheaf.germ U x x.property ψ := by
  apply (dualAt M x).injective
  refine (M.isBaseChange_germₗ x hU).algHom_ext _ _ ?_
  intro t
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hz.ge (Submodule.mem_top (x := t)))
  change dualAt M x _ (M.presheaf.germ U x x.property (a • z)) =
    dualAt M x _ (M.presheaf.germ U x x.property (a • z))
  rw [germ_smul, _root_.map_smul, _root_.map_smul,dualAt_germ,dualAt_germ,h]

theorem eval_injective : Function.Injective (fun φ : Γ(functional M,U) => value M φ z) := by
  intro φ ψ e
  refine TopCat.Presheaf.section_ext ⟨(functional M).presheaf,(functional M).isSheaf⟩ U φ ψ ?_
  intro x hx
  exact germ_ext M hU z hz ⟨x,hx⟩ φ ψ (congrArg (X.presheaf.germ U x hx).hom e)
end

end
end EPI.Incidence.NormalDirections.Tangent
