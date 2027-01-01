import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-! Native actual affine closed pullback sections: the true affine
base-change tensor identification and the actual surjective coordinate
map give surjectivity of pullback, before any dependent row arguments. -/
namespace EPI.NativeClosedAffineSections
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
universe u
/-- Actual affine base change along an actual closed immersion with its surjective
coordinate-ring map; no supplied rank or section surjectivity. -/
theorem actual_native_closed_affine_pullback_sections_surjective
    {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z] (a : Z ⟶ Y)
    [IsClosedImmersion a] (N : Y.Modules) [N.IsQuasicoherent] :
    Function.Surjective (a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge) := by
  let A := Γ(Y,⊤)
  let B := Γ(Z,⊤)
  let P := (Scheme.Modules.pullback a).obj N
  let : Module A Γ(N,⊤) :=
    inferInstanceAs (Module Γ(Y,⊤) ((sectionsFunctor (⊤ : Y.Opens)).obj N))
  let : Module B Γ(P,⊤) :=
    inferInstanceAs (Module Γ(Z,⊤) ((sectionsFunctor (⊤ : Z.Opens)).obj P))
  let : Algebra A B := (a.appLE ⊤ ⊤ a.preimage_top.ge).hom.toAlgebra
  let : Module A Γ(P,⊤) := Module.compHom _ (algebraMap A B)
  let : IsScalarTower A B Γ(P,⊤) := IsScalarTower.of_compHom _ _ _
  let φ : Γ(N,⊤) →ₗ[A] Γ(P,⊤) :=
    { toFun := a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge
      map_add' := map_add _
      map_smul' := fun r s => by
        change a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge (r • s) =
          (algebraMap A B r) • a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge s
        exact (a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge).map_smulₛₗ r s }
  have hBase := a.isBaseChange_pullbackSectionsLE N (isAffineOpen_top Y)
    (isAffineOpen_top Z) a.preimage_top.ge (fun _ => rfl) φ (fun _ => rfl)
  have hRing : Function.Surjective (algebraMap A B) := by
    change Function.Surjective (a.appLE ⊤ ⊤ a.preimage_top.ge)
    have ha : a.appLE ⊤ ⊤ a.preimage_top.ge = a.appTop := a.appLE_eq_app
    rw [ha]
    exact a.app_surjective ⊤ (isAffineOpen_top Y)
  let e : B ⊗[A] Γ(N,⊤) ≃ₗ[B] Γ(P,⊤) := hBase.equiv
  have hMk : Function.Surjective (TensorProduct.mk A B Γ(N,⊤) (1 : B)) :=
    TensorProduct.mk_surjective (R := A) (S := B) (M := Γ(N,⊤)) hRing
  intro y
  obtain ⟨w,hw⟩ := e.surjective y
  obtain ⟨x,hx⟩ := hMk w
  have hRead : e ((TensorProduct.mk A B Γ(N,⊤) 1) x) = φ x :=
    (hBase.equiv_tmul 1 x).trans (one_smul B (φ x))
  have hEq : φ x = y := hRead.symm.trans
    ((congrArg (fun t : B ⊗[A] Γ(N,⊤) => e t) hx).trans hw)
  exact ⟨x,hEq⟩



end
end EPI.NativeClosedAffineSections
