import BiranIINativeThreeReesLaurentFraction
import BiranIINativeThreeReesLaurentSections
import BiranIINativeNonzeroReesOffCenter

/-! Literal three-coordinate origin maximal-ideal Rees Proj
integrality via actual nonzero Rees coefficient provider. No
new domain assumption or replacement scheme. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeNonzeroReesOffCenter
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
theorem nativeReesIntegral : IsIntegral (Xr k) :=
  actual_nonzero_native_rees_proj_integral (origin k) (MvPolynomial.X (0 : Fin 3))
    (Ideal.subset_span ⟨0,rfl⟩) (MvPolynomial.X_ne_zero 0)


end
end BiranII.NativeThreeReesStructureAcyclic
