import BiranIIActualNativeRealNefSectionNonnegative

/-! Paper II, Proposition 4.5. For a literal nef integral line class F on the original factorial
surface, any effective class A with F·A=1 has an actual prime divisor C with F·C=1. The proof
decomposes the actual effective Cartier divisor into its effective Weil divisor; nonnegative
integer intersection contributions have total one. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_nef_effective_unit_pair_prime
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (F A : LineBundleClass X)
    (hN : ∀ η : CodimensionOnePoint X, 0 ≤
      classIntersectionNumber k X F (primeDivisorClass η))
    (hA : 0 < EPI.Incidence.Coble.GeometricNef.betti k A 0)
    (hPair : classIntersectionNumber k X F A = 1) :
    ∃ η : CodimensionOnePoint X, classIntersectionNumber k X F (primeDivisorClass η) = 1 := by
  classical
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  obtain ⟨I,hI,hClass⟩ := EPI.Incidence.Coble.GeometricNef.represented k hA
  let T : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X := ofEffectiveCartier hI
  let D : SchemeWeilDivisor X := T.toWeilDivisor
  have hD : 0 ≤ D :=
    (isEffective_iff_toWeilDivisor_nonneg T).mp (isEffective_ofEffectiveCartier hI)
  have hClass' : weilToLineBundleClassHom X D = Additive.ofMul A := by
    change weilToLineBundleClassHom X T.toWeilDivisor = Additive.ofMul A
    rw [weilToLineBundleClassHom_toWeilDivisor]
    change Additive.ofMul (ofEffectiveCartier hI).toLineBundleClass = Additive.ofMul A
    rw [toLineBundleClass_ofEffectiveCartier,hClass,inv_inv]
  let p (η : CodimensionOnePoint X) : ℤ :=
    classIntersectionNumber k X F (primeDivisorClass η)
  let q (η : CodimensionOnePoint X) : ℤ := D η * p η
  have hP (η : CodimensionOnePoint X) : 0 ≤ p η := hN η
  have hQ (η : CodimensionOnePoint X) : 0 ≤ q η :=
    mul_nonneg (WeilDivisor.coeff_nonneg hD η) (hP η)
  have hSum : (∑ η ∈ D.support, q η) = 1 := by
    have h := classIntersectionNumber_weilToLineBundleClassHom_right k hdim F D
    rw [hClass',toMul_ofMul,hPair] at h
    exact h.symm
  obtain ⟨η,hη,hηpos⟩ : ∃ η ∈ D.support, 0 < q η := by
    by_contra h
    have hz (η : CodimensionOnePoint X) (hη : η ∈ D.support) : q η ≤ 0 :=
      le_of_not_gt (fun hpos => h ⟨η,hη,hpos⟩)
    have hn : (∑ η ∈ D.support, q η) ≤ 0 := Finset.sum_nonpos hz
    rw [hSum] at hn
    omega
  have hηle : q η ≤ 1 := by
    have h := Finset.single_le_sum (fun ζ _ => hQ ζ) hη
    rw [hSum] at h
    exact h
  have hηeq : q η = 1 := by omega
  have hdvd : p η ∣ (1 : ℤ) := ⟨D η,by rw [mul_comm]; exact hηeq.symm⟩
  exact ⟨η,Int.eq_one_of_dvd_one (hP η) hdvd⟩

end
end BiranII.JointOrdinary
