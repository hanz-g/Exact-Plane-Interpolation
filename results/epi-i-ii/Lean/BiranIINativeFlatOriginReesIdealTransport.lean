import BiranIINativeThreeReesFlatStructureTop
import BiranIINativeThreeReesFlatHigherZero

/-! Transport the exact canonical flat origin Rees H⁰ and positive
structure vanishing to the **given ideal** K in the coefficient ring.
The actual ideal equality is eliminated before elaborating the
dependent Proj fields. This prevents repeating that conversion in
the full original marked geometric telescope. -/
namespace BiranII.NativeFlatOriginReesIdealTransport
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeThreeReesLaurentFraction
open BiranII.OriginalFirstMarkedFlatReesHZero BiranII.OriginalFirstMarkedFlatReesAcyclic
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_flat_origin_rees_HZero_of_ideal_eq
    (k C : Type u) [Field k] [CommRing C]
    (K : Ideal C) (f : base k →+* C) (hf : f.Flat)
    (hK : (origin k).map f = K) :
    Function.Bijective ((Proj.toSpecCoeff (R := C) (reesAlgebra.grade K)).appTop) := by
  subst K
  exact actual_native_three_rees_flat_extension_structure_sections k C f hf

theorem actual_native_flat_origin_rees_higher_zero_of_ideal_eq
    (k C : Type u) [Field k] [CommRing C]
    (K : Ideal C) (f : base k →+* C) (hf : f.Flat)
    (hK : (origin k).map f = K) :
    ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit
      (Proj (reesAlgebra.grade K)).ringCatSheaf) (n+1)) := by
  subst K
  exact actual_native_three_rees_flat_extension_higher_zero k C f hf

end
end BiranII.NativeFlatOriginReesIdealTransport
