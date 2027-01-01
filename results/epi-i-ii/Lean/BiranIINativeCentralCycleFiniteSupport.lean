import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! Paper II Proposition 2.1 central cycle degree dévissage:
zero-dimensional corrections contribute no degree. Work with the
actual annihilator subscheme (including nilpotents) of a coherent
module, not a reduced support surrogate. -/
namespace BiranII.NativeCentralCycleFiniteSupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Tensoring a finite-supported coherent module by an actual line
does not change its isomorphism class, even on a nonreduced curve. -/
theorem actual_native_central_cycle_finite_support_twist
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M : X.Modules) [M.IsFinitePresentation] (L : InvertibleSheaf X)
    (hfin : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    Nonempty (L.obj ⊗ M ≅ M) := by
  let hM (U : X.affineOpens) : Module.Finite Γ(X,U) Γ(M,U) :=
    M.finite_sections_of_isAffineOpen U U.property
  let I := M.annihilator hM
  let i := I.subschemeι
  let g := i ≫ X ↘ Spec (CommRingCat.of k)
  let _ : I.subscheme.Over (Spec (CommRingCat.of k)) := ⟨g⟩
  let _ : IsFinite g := M.isFinite_subschemeι_annihilator_comp
    hM (X ↘ Spec (CommRingCat.of k)) hfin
  let _ : IsAffine I.subscheme := isAffine_of_isAffineHom g
  let _ : Algebra k Γ(I.subscheme,⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop).hom.toAlgebra
  let _ : Module.Finite k Γ(I.subscheme,⊤) := g.moduleFinite_appTop rfl
  let _ : IsArtinianRing Γ(I.subscheme,⊤) := IsArtinianRing.of_finite k _
  let _ : Finite (MaximalSpectrum Γ(I.subscheme,⊤)) := inferInstance
  obtain ⟨G,⟨e⟩⟩ := M.exists_iso_pushforward_subschemeι_annihilator hM
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let P : X.Modules := (Scheme.Modules.pushforward i).obj G
  let eM : M ≅ P := e
  let eB : E.obj.obj ⊗ P ≅ ⨁ fun _ : Fin 1 => P :=
    i.tensorPushforwardIsoBiproduct E G
  exact ⟨whiskerLeftIso L.obj eM ≪≫
    whiskerRightIso (eqToIso hE.symm) P ≪≫ eB ≪≫
    biproductUniqueIso (fun _ : Fin 1 => P) ≪≫ eM.symm⟩

/-- The zero-dimensional correction to the central curve degree is
zero at the actual Euler-characteristic level. -/
theorem actual_native_central_cycle_finite_support_euler
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M : X.Modules) [M.IsFinitePresentation] (L : InvertibleSheaf X)
    (hfin : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    eulerCharBelow k X (L.obj ⊗ M) 2 = eulerCharBelow k X M 2 := by
  obtain ⟨e⟩ := actual_native_central_cycle_finite_support_twist k M L hfin
  exact Scheme.Modules.eulerCharBelow_congr k e 2

end
end BiranII.NativeCentralCycleFiniteSupport
