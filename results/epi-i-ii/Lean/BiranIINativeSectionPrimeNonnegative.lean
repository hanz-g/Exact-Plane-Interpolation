import BiranIINativeCartierSupportCoefficientZero
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-! One actual section of an actual line bundle which does not
vanish at a selected actual codimension-one point implies
nonnegative native surface intersection with that prime. Its
actual effective Cartier zero divisor avoids the selected prime,
so the corresponding effective Weil sum has no self term. -/
namespace BiranII.NativeSectionPrimeNonnegative
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open SchemeWeilDivisor
open BiranII.NativeFixedFreeLineWeilRepresentation
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_section_prime_nonnegative
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2) (L : InvertibleSheaf X)
    (η : CodimensionOnePoint X) (t : Γ(L.obj,⊤))
    (htη : (η : X) ∈ L.obj.nonvanishingLocus t) :
    0 ≤ classIntersectionNumber k X (mk L) (primeDivisorClass η) := by
  classical
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  have ht : t ≠ 0 := by
    intro hz
    rw [hz,Scheme.Modules.nonvanishingLocus_zero] at htη
    exact htη
  let I : X.IdealSheafData := L.zeroIdealSheaf t
  have hη : (η : X) ∉ I.support :=
    (L.notMem_support_zeroIdealSheaf_iff t (η : X)).mpr htη
  have hI : I.IsEffectiveCartier := L.isEffectiveCartier_zeroIdealSheaf ht
  have hInv : mk hI.toInvertibleSheaf = (mk L)⁻¹ :=
    L.mk_toInvertibleSheaf_zeroIdealSheaf ht
  let C : Scheme.CartierDivisor X := ofEffectiveCartier hI
  let D : SchemeWeilDivisor X := C.toWeilDivisor
  have hD : 0 ≤ D :=
    (isEffective_iff_toWeilDivisor_nonneg C).mp (isEffective_ofEffectiveCartier hI)
  have hCoeff : D η = 0 := actual_native_cartier_notMem_support_coeff_zero I hI η hη
  have hC : C.toLineBundleClass = mk L := by
    change (ofEffectiveCartier hI).toLineBundleClass = mk L
    rw [toLineBundleClass_ofEffectiveCartier,hInv,inv_inv]
  have hDClass : weilToLineBundleClassHom X D = Additive.ofMul (mk L) := by
    change weilToLineBundleClassHom X C.toWeilDivisor = _
    rw [weilToLineBundleClassHom_toWeilDivisor,hC]
  have hDClass' : (weilToLineBundleClassHom X D).toMul = mk L :=
    congrArg Additive.toMul hDClass
  rw [←hDClass',classIntersectionNumber_weilToLineBundleClassHom_left k hdim]
  apply Finsupp.sum_nonneg
  intro q hq
  have hn : q ≠ η := by
    intro he
    subst q
    exact (Finsupp.mem_support_iff.mp hq) hCoeff
  exact mul_nonneg ((Finsupp.le_def.mp hD) q)
    (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim hn)

end
end BiranII.NativeSectionPrimeNonnegative
