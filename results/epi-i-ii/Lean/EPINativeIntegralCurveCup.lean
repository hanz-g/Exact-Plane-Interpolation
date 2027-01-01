import TauCeti.AlgebraicGeometry.Cohomology.CupProduct
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! The actual section action on H¹ of the unit. Its bilinearity is the
official cup product followed by the actual linear left unitor, not a
newly elaborated additivity/scalar-action proof. -/
namespace EPI.NativeIntegralCurveClifford
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Identify the actual coefficient arrow before applying cohomology. -/
private theorem unit_tensor_section_comp_leftUnitor {X : Scheme.{u}} (M : X.Modules)
    (s : Γ(M,⊤)) :
    tensorWithSection (𝟙_ X.Modules) s ≫ (λ_ M).hom = M.unitHomEquivTop.symm s := by
  let U : X.Modules := 𝟙_ X.Modules
  let f : U ⟶ M := M.unitHomEquivTop.symm s
  have hNat : U ◁ f ≫ (λ_ M).hom = (λ_ U).hom ≫ f :=
    leftUnitor_naturality f
  have hUnit : (λ_ U).hom = (ρ_ U).hom := unitors_equal (C := X.Modules)
  calc
    tensorWithSection U s ≫ (λ_ M).hom =
        ((ρ_ U).inv ≫ U ◁ f) ≫ (λ_ M).hom :=
      congrArg (fun a : U ⟶ U ⊗ M => a ≫ (λ_ M).hom) (tensorWithSection_def U s)
    _ = (ρ_ U).inv ≫ (U ◁ f ≫ (λ_ M).hom) := Category.assoc _ _ _
    _ = (ρ_ U).inv ≫ ((λ_ U).hom ≫ f) :=
      congrArg (fun a : U ⊗ U ⟶ M => (ρ_ U).inv ≫ a) hNat
    _ = (ρ_ U).inv ≫ ((ρ_ U).hom ≫ f) :=
      congrArg (fun a : U ⊗ U ⟶ U => (ρ_ U).inv ≫ (a ≫ f)) hUnit
    _ = f := Iso.inv_hom_id_assoc (ρ_ U) f

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Actual cup product H⁰(L) × H¹(O) → H¹(L), transported
through the native left unitor. -/
def sectionHOneCup (L : InvertibleSheaf X) :
    Cohomology L.obj 0 →ₗ[k] Cohomology (𝟙_ X.Modules) 1 →ₗ[k] Cohomology L.obj 1 :=
  let U : X.Modules := 𝟙_ X.Modules
  let m : U ⊗ L.obj ⟶ L.obj := (λ_ L.obj).hom
  let C : Cohomology L.obj 0 →ₗ[k] Cohomology U 1 →ₗ[k] Cohomology (U ⊗ L.obj) 1 :=
    cohomologyCupZeroLeft k L.obj U 1
  C.compr₂ (cohomologyMapBaseLinear k X m 1)

/-- The actual cup action equals the cohomology map of that section. -/
theorem sectionHOneCup_eq (L : InvertibleSheaf X) (s : Cohomology L.obj 0) :
    sectionHOneCup k L s =
      cohomologyMapBaseLinear k X (M := (𝟙_ X.Modules))
        (L.obj.unitHomEquivTop.symm (cohomologyZeroBaseLinearEquiv k X L.obj s)) 1 := by
  let U : X.Modules := 𝟙_ X.Modules
  let v := cohomologyZeroBaseLinearEquiv k X L.obj s
  let u : U ⟶ L.obj := L.obj.unitHomEquivTop.symm v
  let m : U ⊗ L.obj ⟶ L.obj := (λ_ L.obj).hom
  have hArrow : tensorWithSection U v ≫ m = u :=
    unit_tensor_section_comp_leftUnitor L.obj v
  apply LinearMap.ext
  intro x
  change (cohomologyMapBaseLinear k X m 1) (cohomologyCupZeroLeft k L.obj U 1 s x) =
    cohomologyMapBaseLinear k X u 1 x
  have hCup : cohomologyCupZeroLeft k L.obj U 1 s x =
      cohomologyMapBaseLinear k X (tensorWithSection U v) 1 x :=
    cohomologyCupZeroLeft_apply k 1 s x
  calc
    _ = (cohomologyMapBaseLinear k X m 1)
        (cohomologyMapBaseLinear k X (tensorWithSection U v) 1 x) :=
      congrArg (fun y : Cohomology (U ⊗ L.obj) 1 => cohomologyMapBaseLinear k X m 1 y) hCup
    _ = cohomologyMapBaseLinear k X (tensorWithSection U v ≫ m) 1 x :=
      (LinearMap.congr_fun (cohomologyMapBaseLinear_comp k X (tensorWithSection U v) m 1) x).symm
    _ = cohomologyMapBaseLinear k X u 1 x :=
      congrArg (fun f : U ⟶ L.obj => cohomologyMapBaseLinear k X f 1 x) hArrow

end
end EPI.NativeIntegralCurveClifford
