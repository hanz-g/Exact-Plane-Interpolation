import EPIActualOpenNativeCofinalExceptionalFrames

/-! The over-site comparison in the genuine native Hom restriction
and the direct composition comparison used by the genuine Rees
frame act by the same restriction of the ambient module. -/
noncomputable section
namespace EPI.ActualOpenDualFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {U V : X.Opens}

theorem native_open_restrict_comparison_eq_direct (M : X.Modules) (h : V ≤ U) :
    nativeOpenRestrictComparison M (homOfLE h) =
      ((restrictFunctorComp (X.homOfLE h) U.ι).symm ≪≫
        restrictFunctorCongr (X.homOfLE_ι h)).app M := by
  apply Iso.ext
  refine Scheme.Modules.hom_ext _ _ fun S => ?_
  ext s
  let i : V.toScheme ⟶ U.toScheme := X.homOfLE h
  let T₀ : X.Opens := V.ι ''ᵁ S
  let T₁ : X.Opens := (i ≫ U.ι) ''ᵁ S
  let T₂ : X.Opens := U.ι ''ᵁ (i ''ᵁ S)
  have h₀ : T₀ = T₁ := by
    apply TopologicalSpace.Opens.ext
    change V.ι '' (S : Set V.toScheme) = (i ≫ U.ι) '' (S : Set V.toScheme)
    exact congrArg (fun g : V.toScheme ⟶ X => g '' (S : Set V.toScheme)) (X.homOfLE_ι h).symm
  have h₁ : T₁ = T₂ := by simp [T₁,T₂]
  let j₀ : T₀ ⟶ T₁ := eqToHom h₀
  let j₁ : T₁ ⟶ T₂ := eqToHom h₁
  let j : T₀ ⟶ T₂ := eqToHom (h₀.trans h₁)
  change M.presheaf.map j.op s = M.presheaf.map j₀.op (M.presheaf.map j₁.op s)
  have hj : j = j₀ ≫ j₁ := Subsingleton.elim _ _
  exact (congrArg (fun k : T₀ ⟶ T₂ => M.presheaf.map k.op s) hj).trans
    (ConcreteCategory.congr_hom (M.presheaf.map_comp j₁.op j₀.op) s)

theorem restrict_native_frame_eq_direct_iso (M : X.Modules) (h : V ≤ U)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) :
    restrictNativeFrame M (homOfLE h) e =
      (restrictUnitIso (X.homOfLE h)).symm ≪≫ (restrictFunctor (X.homOfLE h)).mapIso e ≪≫
        ((restrictFunctorComp (X.homOfLE h) U.ι).symm ≪≫
          restrictFunctorCongr (X.homOfLE_ι h)).app M := by
  change (restrictUnitIso (X.homOfLE h)).symm ≪≫ (restrictFunctor (X.homOfLE h)).mapIso e ≪≫
    nativeOpenRestrictComparison M (homOfLE h) = _
  rw [native_open_restrict_comparison_eq_direct]

end EPI.ActualOpenDualFrame
