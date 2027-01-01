import EPIPaperISexticOriginalCobleDVRSecondGammaACommonAxisCoefficients
import EPIPaperISexticOriginalCobleDVRSecondAxisEulerRowsOnActualOverlap

/-! The same physical Gamma affine sees both homogeneous normalizing
scales. Since P has literal degree twenty and the plane forms degree
six, their true normalized scales obey a∞=y⁴a₀ (not merely an arbitrary
unit multiple). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev J (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (X K i)
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
omit [CharZero K] [IsAlgClosed K] in
private theorem hx (i : Fin 2) : X K i∈grade K 1 := MvPolynomial.isHomogeneous_X _ _

theorem originalCobleDVRSecondAxisNative_actual_reciprocal_normalizing_scale
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V)
    (hX : V≤Z K 0) (hZ : V≤Z K 1) (i : Fin 3)
    (hP : V≤Proj.basicOpen (grade K) (P K)) (a₀ a₁ : (D K v U)ˣ) :
    let σ := originalCobleDVRSecondAxisNativeRead K v U V hV
    let p₀ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 20 (P K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hZ)
    let p₁ := σ (originalCobleGammaBinaryHomogeneousCoeff K 0 20 (P K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hX)
    let b₀ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 6 (forms K i) (forms_grade K i) V hZ)
    let b₁ := σ (originalCobleGammaBinaryHomogeneousCoeff K 0 6 (forms K i) (forms_grade K i) V hX)
    let y := originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ Polynomial.X
    (a₀ : D K v U)*p₀^2=b₀^6 → (a₁ : D K v U)*p₁^2=b₁^6 →
      (a₁ : D K v U)=y^4*(a₀ : D K v U) := by
  let σ := originalCobleDVRSecondAxisNativeRead K v U V hV
  let p₀ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 20 (P K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hZ)
  let p₁ := σ (originalCobleGammaBinaryHomogeneousCoeff K 0 20 (P K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hX)
  let b₀ := σ (originalCobleGammaBinaryHomogeneousCoeff K 1 6 (forms K i) (forms_grade K i) V hZ)
  let b₁ := σ (originalCobleGammaBinaryHomogeneousCoeff K 0 6 (forms K i) (forms_grade K i) V hX)
  let x := originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX Polynomial.X
  let y := originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ Polynomial.X
  let z := originalCobleGammaBinaryHomogeneousCoeff K 0 1 (X K 1) (hx K 1) V hX
  change (a₀ : D K v U)*p₀^2=b₀^6 → (a₁ : D K v U)*p₁^2=b₁^6 →
    (a₁ : D K v U)=y^4*(a₀ : D K v U)
  intro ha₀ ha₁
  have hxy : x*y=1 := originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates K v U V hV hX hZ
  have hxU : IsUnit x := isUnit_iff_exists_inv.mpr ⟨y,hxy⟩
  have hpU : IsUnit p₀ :=
    (originalCobleGammaBinaryHomogeneousCoeff_isUnit K 1 20 (P K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hZ hP).map σ
  have hz : x=σ z := originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient K v U V hV 0 hX
  have hP' : p₁=x^20*p₀ := by
    have h := originalCobleGammaBinary_actual_degree_transition K 20 (P K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hX hZ
    exact (congrArg σ h).trans ((map_mul σ _ _).trans
      (congrArg (fun w => w*p₀) ((map_pow σ _ _).trans (congrArg (·^20) hz.symm))))
  have hB' : b₁=x^6*b₀ := by
    have h := originalCobleGammaBinary_actual_degree_transition K 6 (forms K i) (forms_grade K i) V hX hZ
    exact (congrArg σ h).trans ((map_mul σ _ _).trans
      (congrArg (fun w => w*b₀) ((map_pow σ _ _).trans (congrArg (·^6) hz.symm))))
  have h₄ : y^4*x^40=x^36 := by
    calc
      _ = x^36*(x*y)^4 := by ring
      _ = _ := by rw [hxy,one_pow,mul_one]
  have hh : IsUnit (x^40*p₀^2) := (hxU.pow 40).mul (hpU.pow 2)
  apply hh.mul_right_cancel
  calc
    (a₁ : D K v U)*(x^40*p₀^2) = (a₁ : D K v U)*p₁^2 := by rw [hP']; ring
    _ = b₁^6 := ha₁
    _ = x^36*b₀^6 := by rw [hB']; ring
    _ = (y^4*x^40)*((a₀ : D K v U)*p₀^2) := by rw [h₄,ha₀]
    _ = _ := by ring

theorem originalCobleDVRSecond_actual_reciprocal_coframe_from_finite
    (U : (Y K v).affineOpens) (G F τ y a b c e : Γ(Y K v,U.val))
    (hF : F∈J K v U) (hτ : τ∈J K v U)
    (hG : G-(a*F-c*τ)∈(J K v U)^2)
    (ha : Ideal.Quotient.mk (J K v U) b =
      (Ideal.Quotient.mk (J K v U) y)^4*Ideal.Quotient.mk (J K v U) a)
    (hc : Ideal.Quotient.mk (J K v U) e =
      (Ideal.Quotient.mk (J K v U) y)^4*Ideal.Quotient.mk (J K v U) c-
        (Ideal.Quotient.mk (J K v U) y)^2) :
    (y^4*G+y^2*τ)-(b*F-e*τ)∈(J K v U)^2 := by
  let I := J K v U
  let Q := Ideal.Quotient.mk I
  have hA : y^4*a-b∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub,map_mul,map_pow,ha,sub_self])
  have hC : e-y^4*c+y^2∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_add,map_sub,map_mul,map_pow,map_pow,hc]
    ring)
  have hEq : (y^4*G+y^2*τ)-(b*F-e*τ) =
      y^4*(G-(a*F-c*τ))+(y^4*a-b)*F+(e-y^4*c+y^2)*τ := by ring
  have hf : (y^4*a-b)*F∈I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hA hF
  have ht : (e-y^4*c+y^2)*τ∈I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hC hτ
  exact (congrArg (fun z => z∈I^2) hEq).mpr
    ((I^2).add_mem ((I^2).add_mem ((I^2).mul_mem_left _ hG) hf) ht)

end EPIPaperISexticProj.E0AlgebraicSpecialization
