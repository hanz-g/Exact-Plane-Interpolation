import BiranIINativeReesProjectiveAwayReadback
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The native Rees ratio on the actual homogeneous localization has
a forced value under a marked graph with regular denominator. This
uses the true affine blowup universal relation, without introducing a
different chart or inverting the residue parameter. -/
namespace BiranII.NativeReesRegularRatioValue
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open TauCeti.Localization
open BiranII.OriginalFirstNativeReesOverlapRatios
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_rees_regular_ratio_value
    {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    (J : Ideal S) {a b : S} (ha : a ∈ J) (hb : b ∈ J)
    (e : Away (grade J) (monomialDegreeOne ha) →ₐ[S] R)
    (hreg : IsLeftRegular (algebraMap S R a)) (z : R)
    (hz : algebraMap S R b = algebraMap S R a * z) :
    e (firstNativeReesRatio J ha hb) = z := by
  let D := Ideal.affineBlowup J a (Localization.Away a)
  let eq : Away (grade J) (monomialDegreeOne ha) ≃ₐ[S] D :=
    awayEquivAffineBlowup (Localization.Away a) ha
  let f : D →ₐ[S] R := e.comp eq.symm.toAlgHom
  let y : D := ⟨divBy b a, Ideal.divBy_mem_affineBlowup hb⟩
  have hy : eq (firstNativeReesRatio J ha hb) = y :=
    awayEquivAffineBlowup_apply_mk_monomialDegreeOne (Localization.Away a) ha hb
  have hfe : f y = e (firstNativeReesRatio J ha hb) := by
    rw [← hy]
    change e (eq.symm (eq (firstNativeReesRatio J ha hb))) = _
    rw [AlgEquiv.symm_apply_apply]
  have hv : algebraMap S R a * f y = algebraMap S R b :=
    Ideal.algebraMap_mul_algHom_divBy f hb
  apply hreg
  rw [← hfe]
  exact hv.trans hz

end
end BiranII.NativeReesRegularRatioValue
