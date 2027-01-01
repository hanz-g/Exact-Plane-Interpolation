import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! Actual affine free sections give the native isomorphism to the
restriction of a globally free module. Preserve the original affine
open V and its actual ring, not an unrelated affine model. -/
namespace BiranII.NativeCentralCycleAffineFreeSheaf
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_central_cycle_affine_free_sheaf
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) [M.IsFinitePresentation]
    (V : X.Opens) (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (hFree : Module.Free Γ(X,V) Γ(M,V)) :
    ∃ (I : Type u), Finite I ∧
      Nat.card I = Module.finrank Γ(X,V) Γ(M,V) ∧
      Nonempty (M.restrict V.ι ≅
        Scheme.Modules.restrict (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) V.ι) := by
  let _ : Nonempty V := ⟨⟨genericPoint X,hη⟩⟩
  let R := Γ(X,V)
  let W := Γ(M,V)
  let _ : IsDomain R := inferInstanceAs (IsDomain Γ(X,V))
  let _ : Module.Free R W := hFree
  let _ : Module.Finite R W := M.finite_sections_of_isAffineOpen V hV
  let I := Module.Free.ChooseBasisIndex R W
  let b : Module.Basis I R W := Module.Free.chooseBasis R W
  let _ : Finite I := Finite.of_fintype I
  let P := M.restrict hV.fromSpec
  let e₀ : W ≃ₗ[R] (moduleSpecΓFunctor (R := Γ(X,V))).obj P :=
    ((M.fromSpecSectionsEquiv hV).toAddEquiv.trans P.moduleSpecΓAddEquiv.symm).toLinearEquiv
      fun r w => by
        change P.moduleSpecΓAddEquiv.symm (M.fromSpecSectionsEquiv hV (r • w)) =
          r • P.moduleSpecΓAddEquiv.symm (M.fromSpecSectionsEquiv hV w)
        rw [(M.fromSpecSectionsEquiv hV).map_smul, Scheme.Modules.smul_Spec_def,
          Functor.map_apply_eq_self]
        exact P.moduleSpecΓAddEquiv_symm_smul r (M.fromSpecSectionsEquiv hV w)
  let e₁ : (moduleSpecΓFunctor (R := Γ(X,V))).obj P ≅ ModuleCat.of R (I →₀ R) :=
    (e₀.symm.trans b.repr).toModuleIso
  let eP : P ≅ SheafOfModules.free (R := (Spec Γ(X,V)).ringCatSheaf) I :=
    (asIso P.fromTildeΓ).symm ≪≫
      (tilde.functor (Γ(X,V))).mapIso e₁ ≪≫ tildeFinsupp I
  let j := hV.isoSpec.hom
  let eV : M.restrict V.ι ≅ SheafOfModules.free (R := V.toScheme.ringCatSheaf) I :=
    (restrictFunctorCongr hV.isoSpec_hom_fromSpec.symm).app M ≪≫
      (restrictFunctorComp j hV.fromSpec).app M ≪≫
      (restrictFunctor j).mapIso eP ≪≫ restrictFreeIso j I
  exact ⟨I,inferInstance,(Module.finrank_eq_nat_card_basis b).symm,
    ⟨eV ≪≫ (restrictFreeIso V.ι I).symm⟩⟩

end
end BiranII.NativeCentralCycleAffineFreeSheaf
