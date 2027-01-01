import BiranIIOriginalNativePrunedMarkedLift
import BiranIIOriginalFirstReesGraphTauLift

/-! The literal τ affine-Rees equivalence of the actual original first
center. Rigid membership is introduced only after naming the actual ideal. -/
namespace BiranII.OriginalNativeMarkedAffineG2Chart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstReesGraphTauLift BiranII.OriginalNativePrunedMarkedLift
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "T" => (Polynomial.X : Polynomial A)

def originalG2FixedAffineChartEquiv :
    let J₀ : Ideal (Polynomial A) := J
    ∀ hx : T ∈ J₀,
      HomogeneousLocalization.Away (reesAlgebra.grade J₀) (monomialDegreeOne hx)
        ≃ₐ[Polynomial A] NativeMarkAffine J₀ := by
  intro J₀ hx
  exact @reesAlgebra.awayEquivAffineBlowup (Polynomial A) (inferInstance : CommRing (Polynomial A))
    J₀ T (Localization.Away T) _ _ _ hx

end
end BiranII.OriginalNativeMarkedAffineG2Chart
