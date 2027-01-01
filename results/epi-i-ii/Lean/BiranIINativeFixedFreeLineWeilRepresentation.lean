import BiranIINativeCartierSupportCoefficientZero
import EPINativeMovingCartierPrimeAvoidance
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! Actual nonzero native section of the given fixed-free L gives one
effective Weil divisor. Every actual section avoiding a codimension-one
point is a zero divisor of the same class, so the official native
Weil-Picard kernel produces its principal translate. Use native H0
congruence directly (no large Paper I import). -/
namespace BiranII.NativeFixedFreeLineWeilRepresentation
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open SchemeWeilDivisor
open EPI.NativeMovingCartierPrimeAvoidance
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_fixed_free_line_weil_representation
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (L : InvertibleSheaf X)
    (hL : 0 < Module.finrank k Γ(L.obj,⊤))
    (hNoFixed : ∀ η : CodimensionOnePoint X, ∃ z : Γ(L.obj,⊤),
      (η : X) ∈ L.obj.nonvanishingLocus z) :
    ∃ D : SchemeWeilDivisor X, 0 ≤ D ∧
      weilToLineBundleClassHom X D = Additive.ofMul (LineBundleClass.mk L) ∧
      (∀ η : CodimensionOnePoint X, ∃ g : Additive X.functionFieldˣ,
        0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
        (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) η = 0) ∧
      LineBundleClass.mk (actualMovingLine D) = LineBundleClass.mk L ∧
      Module.finrank k Γ((actualMovingLine D).obj,⊤) =
        Module.finrank k Γ(L.obj,⊤) := by
  classical
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  let _ : Nontrivial Γ(L.obj,⊤) := Module.nontrivial_of_finrank_pos hL
  obtain ⟨z₀,hz₀⟩ := exists_ne (0 : Γ(L.obj,⊤))
  obtain ⟨I,hI,hClass⟩ := L.exists_isEffectiveCartier_of_ne_zero z₀ hz₀
  let T : Scheme.CartierDivisor X := ofEffectiveCartier hI
  let D : SchemeWeilDivisor X := T.toWeilDivisor
  have hD : 0 ≤ D :=
    (isEffective_iff_toWeilDivisor_nonneg T).mp (isEffective_ofEffectiveCartier hI)
  have hTC : T.toLineBundleClass = LineBundleClass.mk L := by
    change (ofEffectiveCartier hI).toLineBundleClass = LineBundleClass.mk L
    rw [toLineBundleClass_ofEffectiveCartier,hClass,inv_inv]
  have hDClass : weilToLineBundleClassHom X D = Additive.ofMul (LineBundleClass.mk L) := by
    change weilToLineBundleClassHom X T.toWeilDivisor = _
    rw [weilToLineBundleClassHom_toWeilDivisor,hTC]
  have hMove (η : CodimensionOnePoint X) : ∃ g : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) η = 0 := by
    obtain ⟨z,hz⟩ := hNoFixed η
    have hz₀ : z ≠ 0 := by
      intro h
      rw [h,Scheme.Modules.nonvanishingLocus_zero] at hz
      exact hz
    let I' := L.zeroIdealSheaf z
    let hI' : I'.IsEffectiveCartier := L.isEffectiveCartier_zeroIdealSheaf hz₀
    let Z : Scheme.CartierDivisor X := ofEffectiveCartier hI'
    have hZC : Z.toLineBundleClass = LineBundleClass.mk L := by
      change (ofEffectiveCartier hI').toLineBundleClass = _
      rw [toLineBundleClass_ofEffectiveCartier,L.mk_toInvertibleSheaf_zeroIdealSheaf hz₀,inv_inv]
    have hZClass : weilToLineBundleClassHom X Z.toWeilDivisor =
        Additive.ofMul (LineBundleClass.mk L) := by
      rw [weilToLineBundleClassHom_toWeilDivisor,hZC]
    have hKer : Z.toWeilDivisor-D ∈ (weilToLineBundleClassHom X).ker := by
      rw [AddMonoidHom.mem_ker,map_sub,hZClass,hDClass,sub_self]
    rw [ker_weilToLineBundleClassHom] at hKer
    obtain ⟨g,hg⟩ :=
      (WeilDivisor.OrderSystem.mem_principalSubgroup (WeilDivisor.OrderSystem.ofScheme X)).mp hKer
    have hEq : D+(WeilDivisor.OrderSystem.ofScheme X).principalDivisor g =
        Z.toWeilDivisor := by
      rw [hg]
      abel
    have hzNot : (η : X) ∉ I'.support :=
      (L.notMem_support_zeroIdealSheaf_iff z (η : X)).mpr hz
    have hZero : WeilDivisor.coeff Z.toWeilDivisor η = 0 :=
      actual_native_cartier_notMem_support_coeff_zero I' hI' η hzNot
    refine ⟨g,?_,?_⟩
    · rw [hEq]
      exact (isEffective_iff_toWeilDivisor_nonneg Z).mp (isEffective_ofEffectiveCartier hI')
    · rw [hEq]
      exact hZero
  have hMovingClass : LineBundleClass.mk (actualMovingLine D) = (weilToLineBundleClassHom X D).toMul := by
    have h := weilToLineBundleClassHom_toWeilDivisor
      (equivCartierDivisorOfUniqueFactorizationMonoid D)
    rw [toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid] at h
    exact (congrArg Additive.toMul h).symm
  have hLClass : LineBundleClass.mk (actualMovingLine D) = LineBundleClass.mk L :=
    hMovingClass.trans (congrArg Additive.toMul hDClass)
  have hH₀ : Module.finrank k Γ((actualMovingLine D).obj,⊤) =
      Module.finrank k Γ(L.obj,⊤) := by
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hLClass
    have h := Scheme.Modules.finrank_cohomology_congr k eL 0
    simpa only [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections] using h
  exact ⟨D,hD,hDClass,hMove,hLClass,hH₀⟩
end
end BiranII.NativeFixedFreeLineWeilRepresentation
