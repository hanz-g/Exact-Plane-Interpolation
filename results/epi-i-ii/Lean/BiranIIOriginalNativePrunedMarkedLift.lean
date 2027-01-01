import BiranIIOriginalNativeTauTensorReverse

/-! The restriction of the actual marked affine Rees lift to its named
denominator-open chart. No regularity on a specialised residue ring is used. -/
namespace BiranII.OriginalNativePrunedMarkedLift
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
set_option autoImplicit false
noncomputable section
universe u

variable {A R : Type u} [CommRing A] [CommRing R]

abbrev NativeMarkAffine (J : Ideal (Polynomial A)) :=
  J.affineBlowup (Polynomial.X : Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))

abbrev NativeMarkDenominator (J : Ideal (Polynomial A)) (d : A) : NativeMarkAffine J :=
  algebraMap (Polynomial A) (NativeMarkAffine J) (Polynomial.C d)

abbrev NativeMarkPruned (J : Ideal (Polynomial A)) (d : A) :=
  Localization.Away (NativeMarkDenominator J d)

variable (J : Ideal (Polynomial A)) (g : Polynomial A →+* R)
variable (hJ : J.map g = Ideal.span ({g Polynomial.X} : Set R))
variable (hreg : IsLeftRegular (g Polynomial.X))

def nativeMarkedAffineLift : NativeMarkAffine J →+* R := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  have hle : J.map (algebraMap (Polynomial A) R) ≤
      Ideal.span ({algebraMap (Polynomial A) R Polynomial.X} : Set R) := hJ.le
  exact (Ideal.affineBlowupLift J (Polynomial.X : Polynomial A)
    (Localization.Away (Polynomial.X : Polynomial A)) hle hreg).toRingHom

theorem native_marked_affine_lift_coeff (a : Polynomial A) :
    nativeMarkedAffineLift J g hJ hreg (algebraMap (Polynomial A) (NativeMarkAffine J) a) = g a := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  have hle : J.map (algebraMap (Polynomial A) R) ≤
      Ideal.span ({algebraMap (Polynomial A) R Polynomial.X} : Set R) := hJ.le
  let f := Ideal.affineBlowupLift J (Polynomial.X : Polynomial A)
    (Localization.Away (Polynomial.X : Polynomial A)) hle hreg
  exact f.commutes a

variable (d : A) (hu : IsUnit (g (Polynomial.C d)))

def nativePrunedMarkedLift : NativeMarkPruned J d →+* R :=
  IsLocalization.Away.lift (NativeMarkDenominator J d)
    (g := nativeMarkedAffineLift J g hJ hreg)
    ((native_marked_affine_lift_coeff J g hJ hreg (Polynomial.C d)).symm ▸ hu)

theorem native_pruned_marked_lift_to_affine :
    (nativePrunedMarkedLift J g hJ hreg d hu).comp
      (algebraMap (NativeMarkAffine J) (NativeMarkPruned J d)) =
      nativeMarkedAffineLift J g hJ hreg :=
  IsLocalization.Away.lift_comp (NativeMarkDenominator J d) _

theorem native_pruned_marked_lift_coeff (a : Polynomial A) :
    nativePrunedMarkedLift J g hJ hreg d hu
      (algebraMap (NativeMarkAffine J) (NativeMarkPruned J d)
        (algebraMap (Polynomial A) (NativeMarkAffine J) a)) = g a :=
  (RingHom.congr_fun (native_pruned_marked_lift_to_affine J g hJ hreg d hu) _).trans
    (native_marked_affine_lift_coeff J g hJ hreg a)

end
end BiranII.OriginalNativePrunedMarkedLift
