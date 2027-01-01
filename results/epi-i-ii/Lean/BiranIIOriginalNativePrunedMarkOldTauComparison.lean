import BiranIIOriginalNativeMarkedAffineG2
import BiranIIOriginalNativePrunedMarkFixedRestriction

/-! The original lift and its exact affine blowup factor before taking the coefficient
localization. No different marked chart is substituted. -/
namespace BiranII.OriginalNativePrunedMarkOldTauComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstReesGraphTauLift BiranII.OriginalNativePrunedMarkedLift
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "T" => (Polynomial.X : Polynomial A)

open BiranII.OriginalNativeMarkedAffineG2 BiranII.OriginalNativePrunedMarkFixedRestriction
open BiranII.OriginalNativePrunedReesRestriction

/-- Restrict the real native pruned marked lift to the literal old first τ chart. -/
theorem actual_original_native_pruned_mark_old_tau_comparison
    (g : Polynomial A →+* R) :
    let J₀ : Ideal (Polynomial A) := J
    let oldF := originalFirstGraphTauRingLift (v := v) (π := π) (hv := hv) (I := I) g
    ∀ (hx : T ∈ J₀) (hJ : J₀.map g = Ideal.span ({g T} : Set R)) (hreg : IsLeftRegular (g T))
      (d : A) (hu : IsUnit (g (Polynomial.C d))),
      let W := HomogeneousLocalization.Away (reesAlgebra.grade J₀) (monomialDegreeOne hx)
      let N := NativeMarkPruned J₀ d
      let res : W →+* N := originalNativePrunedReesRestriction J₀ d hx
      let m : N →+* R := nativePrunedMarkedLift J₀ g hJ hreg d hu
      let _ : Algebra (Polynomial A) R := g.toAlgebra
      let old : W →+* R := (oldF hx hJ hreg).toRingHom
      m.comp res = old := by
  intro J₀ oldF hx hJ hreg d hu W N res m inst old
  let H := NativeMarkAffine J₀
  let E : W ≃ₐ[Polynomial A] H :=
    @reesAlgebra.awayEquivAffineBlowup (Polynomial A) (inferInstance : CommRing (Polynomial A))
      J₀ T (Localization.Away T) _ _ _ hx
  let lower : H →+* R := nativeMarkedAffineLift J₀ g hJ hreg
  let fact := actual_original_g2_ring_lift_native_affine_factor
    (v := v) (π := π) (hv := hv) (I := I) g
  have hF : m.comp res = lower.comp E.toAlgHom.toRingHom :=
    actual_native_pruned_mark_fixed_restriction J₀ g hx hJ hreg d hu
  have h2 : old = lower.comp E.toAlgHom.toRingHom := fact hx hJ hreg
  exact hF.trans h2.symm

end
end BiranII.OriginalNativePrunedMarkOldTauComparison
