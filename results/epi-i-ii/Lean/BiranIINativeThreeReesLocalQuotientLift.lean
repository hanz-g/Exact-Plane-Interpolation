import BiranIINativeThreeReesFrame
import BiranIINativeThreeReesIntegral
import BiranIINativeIntegralAffineQuotient

/-! Exact local lifting on one genuine affine singleton Rees chart,
from the actual integral quotient lemma and actual frame. Isolates
the native local step from global glue and generic H¹. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIntegralAffineQuotient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

theorem actual_native_three_rees_local_quotient_lift
    (M N : (Xr k).Modules) (f : O k ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0)
    (hC : (ShortComplex.mk f g hfg).ShortExact) (i : Fin 3) :
    Function.Surjective (g.app (S k i)) := by
  let C := ShortComplex.mk f g hfg
  let _ : IsIntegral (Xr k) := nativeReesIntegral k
  let _ : Mono C.f := hC.mono_f
  let _ : Epi C.g := hC.epi_g
  exact native_framed_affine_quotient_lifts_on_integral C hC.exact (S k i)
    (nativeReesAffineS k i) (nativeReesFrame k _)

end
end BiranII.NativeThreeReesStructureAcyclic
