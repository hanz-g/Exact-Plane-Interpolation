import BiranIIOriginalNativeMarkedAffineG2Chart

/-! The original lift and its exact affine blowup factor before taking the coefficient
localization. No different marked chart is substituted. -/
namespace BiranII.OriginalNativeMarkedAffineG2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstReesGraphTauLift BiranII.OriginalNativePrunedMarkedLift
open reesAlgebra BiranII.OriginalNativeMarkedAffineG2Chart
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "T" => (Polynomial.X : Polynomial A)

private def g2RingLiftFamily
    (L : Ideal (Polynomial A)) (g : Polynomial A →+* R)
    (lift : ∀ (hx : T ∈ L)
      (_hL : L.map g = Ideal.span ({g T} : Set R)) (_hreg : IsLeftRegular (g T)),
      let _ : Algebra (Polynomial A) R := g.toAlgebra
      HomogeneousLocalization.Away (reesAlgebra.grade L) (monomialDegreeOne hx) →ₐ[Polynomial A] R) :
    ∀ (hx : T ∈ L)
      (_hL : L.map g = Ideal.span ({g T} : Set R)) (_hreg : IsLeftRegular (g T)),
      HomogeneousLocalization.Away (reesAlgebra.grade L) (monomialDegreeOne hx) →+* R := by
  intro hx hL hreg
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  let f : HomogeneousLocalization.Away (reesAlgebra.grade L) (monomialDegreeOne hx) →ₐ[Polynomial A] R :=
    lift hx hL hreg
  exact f.toRingHom

theorem actual_original_g2_ring_lift_native_affine_factor
    (g : Polynomial A →+* R) :
    let J₀ : Ideal (Polynomial A) := J
    let EF : ∀ hx : T ∈ J₀,
        HomogeneousLocalization.Away (reesAlgebra.grade J₀) (monomialDegreeOne hx)
          ≃ₐ[Polynomial A] NativeMarkAffine J₀ :=
      originalG2FixedAffineChartEquiv (v := v) (π := π) (hv := hv) (I := I)
    let OF := g2RingLiftFamily J₀ g
      (originalFirstGraphTauRingLift (v := v) (π := π) (hv := hv) (I := I) g)
    ∀ (hx : T ∈ J₀) (hJ : J₀.map g = Ideal.span ({g T} : Set R)) (hreg : IsLeftRegular (g T)),
      let W := HomogeneousLocalization.Away (reesAlgebra.grade J₀) (monomialDegreeOne hx)
      let H := NativeMarkAffine J₀
      let E : W ≃ₐ[Polynomial A] H := EF hx
      let old : W →+* R := OF hx hJ hreg
      let lower : H →+* R := nativeMarkedAffineLift J₀ g hJ hreg
      old = lower.comp E.toAlgHom.toRingHom := by
  intro J₀ EF OF hx hJ hreg W H E old lower
  apply RingHom.ext
  intro x
  rfl

end
end BiranII.OriginalNativeMarkedAffineG2
