import BiranIIOriginalNativePrunedMarkedLift
import BiranIIOriginalNativePrunedReesRestriction

/-! The localized mark restricts to the old affine mark before using the
old chart's identification with the geometric first-center chart. -/
namespace BiranII.OriginalNativePrunedMarkFixedRestriction
open BiranII.OriginalNativePrunedMarkedLift BiranII.OriginalNativePrunedReesRestriction
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable {A R : Type u} [CommRing A] [CommRing R]
variable (J : Ideal (Polynomial A)) (g : Polynomial A →+* R)
variable (hx : (Polynomial.X : Polynomial A) ∈ J)
variable (hJ : J.map g = Ideal.span ({g Polynomial.X} : Set R))
variable (hreg : IsLeftRegular (g Polynomial.X))
variable (d : A) (hu : IsUnit (g (Polynomial.C d)))

theorem actual_native_pruned_mark_fixed_restriction :
    let W := HomogeneousLocalization.Away (reesAlgebra.grade J) (monomialDegreeOne hx)
    let H := NativeMarkAffine J
    let N := NativeMarkPruned J d
    let E : W ≃ₐ[Polynomial A] H :=
      awayEquivAffineBlowup (Localization.Away (Polynomial.X : Polynomial A)) hx
    let r : W →+* N := originalNativePrunedReesRestriction J d hx
    let f : N →+* R := nativePrunedMarkedLift J g hJ hreg d hu
    f.comp r = (nativeMarkedAffineLift J g hJ hreg).comp E.toAlgHom.toRingHom := by
  intro W H N E r f
  have hleft : f.comp (algebraMap H N) = nativeMarkedAffineLift J g hJ hreg :=
    native_pruned_marked_lift_to_affine J g hJ hreg d hu
  apply RingHom.ext
  intro x
  change (f.comp (algebraMap H N)) (E x) = nativeMarkedAffineLift J g hJ hreg (E x)
  exact RingHom.congr_fun hleft (E x)

end
end BiranII.OriginalNativePrunedMarkFixedRestriction
