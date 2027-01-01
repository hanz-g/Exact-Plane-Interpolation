import EPIPaperISexticOriginalCobleActualTranslatedEulerArcGerms
import EPIPaperISexticOriginalCobleDVRActualGammaABranchCorrectionField

/-! Exact translated correction on the original conductor complement
and all twenty physical branches. The difference of the two rational
targets has conductor-square multiple in the unchanged SrcA ring.
The previous actual principal-open section theorem is reused directly. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E := algebraMap K[X] (RatFunc K)
private abbrev η := literalRatPointSource K
private abbrev p := originalCobleEulerAllBranchPolynomial K
private abbrev P := actualAChartXZPolynomial K (p K)
private abbrev pole (i : Fin 3) := originalCobleEulerPoleParameter K i
private abbrev f (i : Fin 3) : K[X] := Polynomial.X - Polynomial.C (pole K i)
private abbrev Q := f K 0*f K 1*f K 2
private abbrev N (shift : K) : K[X] := Polynomial.X -
  Polynomial.C (pole K 0+pole K 1+pole K 2+2*shift)
private abbrev X := Spec (CommRingCat.of (SrcA K))
private abbrev D (e : SrcA K) : (X K).Opens := PrimeSpectrum.basicOpen e
private abbrev L := CommRingCat.of (RatFunc K)

abbrev originalCobleActualGammaA_translated_finite_correction_value (shift : K) (a : SrcA K) : RatFunc K :=
  η K a / (η K (P K))^2 - originalCobleActualTranslatedEulerThreePoleRational K shift

theorem originalCobleActualTranslatedEulerThreePoleRational_mul_conductor_sq (shift : K) :
    ∃ c : SrcA K, originalCobleActualTranslatedEulerThreePoleRational K shift * (η K (P K))^2 = η K c := by
  obtain ⟨b,hb⟩ := originalCobleActualEulerThreePoleDenominator_dvd_conductor K
  let F : K[X] →+* RatFunc K := E K
  have hn (a : K) : F (Polynomial.X-Polynomial.C a) ≠ 0 :=
    fun e => Polynomial.X_sub_C_ne_zero a ((RatFunc.algebraMap_injective K) (e.trans (map_zero F).symm))
  have hQ : F (Q K) ≠ 0 := by
    change F (f K 0 * f K 1 * f K 2) ≠ 0
    rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)
  have hP : η K (P K) = F (Q K) * F b :=
    (originalCobleActualA_polynomial_rational K (p K)).trans
      ((congrArg F hb).trans (map_mul F _ _))
  refine ⟨actualAChartXZPolynomial K (N K shift * Q K * b^2),?_⟩
  have hR : F (N K shift * Q K * b^2) = F (N K shift) * F (Q K) * (F b)^2 :=
    (map_mul F (N K shift * Q K) (b^2)).trans
      (congrArg₂ (fun a z : RatFunc K => a*z) (map_mul F (N K shift) (Q K)) (map_pow F b 2))
  change (F (N K shift) / F (Q K)) * (η K (P K))^2 = _
  calc
    _ = (F (N K shift) / F (Q K)) * (F (Q K) * F b)^2 :=
      congrArg (fun z => (F (N K shift)/F (Q K))*z^2) hP
    _ = ((F (N K shift)/F (Q K))*F (Q K)) * (F (Q K)*(F b)^2) := by ring
    _ = F (N K shift) * (F (Q K)*(F b)^2) :=
      congrArg (fun z => z * (F (Q K)*(F b)^2)) (div_mul_cancel₀ _ hQ)
    _ = F (N K shift) * F (Q K) * (F b)^2 := (mul_assoc _ _ _).symm
    _ = F (N K shift * Q K * b^2) := hR.symm
    _ = _ := (originalCobleActualA_polynomial_rational K (N K shift * Q K * b^2)).symm

theorem originalCobleActualGammaA_translated_correction_on_conductor_complement
    (shift : K) (a : SrcA K) (hP : P K ≠ 0) :
    ∃ z : Γ((D K (P K)).toScheme,⊤),
      (Scheme.ΓSpecIso (L K)).hom
        ((originalCobleActualGammaA_principal_generic K (P K) hP).appTop z) =
        originalCobleActualGammaA_translated_finite_correction_value K shift a := by
  obtain ⟨cShift,hShift⟩ := originalCobleActualTranslatedEulerThreePoleRational_mul_conductor_sq K shift
  obtain ⟨c₀,h₀⟩ := originalCobleActualEulerThreePoleRational_mul_conductor_sq K
  let den := (η K (P K))^2
  have hDen : den ≠ 0 := pow_ne_zero 2 fun e =>
    hP ((literalRatPointSource_injective K) (e.trans (map_zero _).symm))
  have hDivShift : η K cShift/den = originalCobleActualTranslatedEulerThreePoleRational K shift :=
    (congrArg (fun z : RatFunc K => z/den) hShift.symm).trans (mul_div_cancel_right₀ _ hDen)
  have hDiv₀ : η K c₀/den = originalCobleActualEulerThreePoleRational K :=
    (congrArg (fun z : RatFunc K => z/den) h₀.symm).trans (mul_div_cancel_right₀ _ hDen)
  obtain ⟨z,hz⟩ := originalCobleActualGammaA_correction_on_conductor_complement K (a-(cShift-c₀)) hP
  refine ⟨z,hz.trans ?_⟩
  change η K (a-(cShift-c₀))/den-originalCobleActualEulerThreePoleRational K =
    η K a/den-originalCobleActualTranslatedEulerThreePoleRational K shift
  simp only [map_sub,sub_div]
  rw [hDivShift,hDiv₀]
  ring

theorem originalCobleActualGammaA_translated_finite_correction_of_named_branches
    (shift : K) (a : SrcA K) (hP : P K ≠ 0)
    (hBranch : ∀ j : ActualE0BranchIndex, ∃ (d : SrcA K) (hd : d ≠ 0),
      originalCobleActualABranchPrime K j ∈ D K d ∧
      ∃ z : Γ((D K d).toScheme,⊤),
        (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K d hd).appTop z) =
          originalCobleActualGammaA_translated_finite_correction_value K shift a) :
    ∃ e : SrcA K, η K e = originalCobleActualGammaA_translated_finite_correction_value K shift a := by
  apply originalCobleActualGammaA_all_local_rational_reads_yield_coefficient
  intro q
  by_cases h : q ∈ D K (P K)
  · obtain ⟨z,hz⟩ := originalCobleActualGammaA_translated_correction_on_conductor_complement K shift a hP
    exact ⟨P K,hP,h,z,hz⟩
  · have hm : P K ∈ q.asIdeal := not_not.mp (fun z => h ((PrimeSpectrum.mem_basicOpen (P K) q).mpr z))
    obtain ⟨j,rfl⟩ := (originalCobleActualGammaA_conductor_support_exact K q).mp hm
    exact hBranch j

theorem originalCobleDVRActualGammaA_translated_coframe_correction_add_remainder
    (v : Fin 10 → K × K) (i : Fin 10) (shift : K) (H : SrcA K) (c : RatFunc K)
    (hP : P K ≠ 0)
    (h : η K H - η K (originalCobleAffineNormalizationFromPlane K
      (originalCobleEulerDVRDirectionalPolynomial K v i)) = (η K (P K))^2*c) :
    η K ((originalCobleCoframeFormFiniteA K)^6)*c +
      (originalCobleDVRActualNormalizedDirectionalRational K v i
        - originalCobleActualTranslatedEulerThreePoleRational K shift) =
      originalCobleActualGammaA_translated_finite_correction_value K shift
        (((originalCobleCoframeFormFiniteA K)^6)*H) := by
  let A := (originalCobleCoframeFormFiniteA K)^6
  let R₀ := originalCobleActualEulerThreePoleRational K
  let RShift := originalCobleActualTranslatedEulerThreePoleRational K shift
  let T := originalCobleDVRActualNormalizedDirectionalRational K v i
  have hOld := originalCobleDVRActualGammaA_coframe_correction_add_remainder K v i H c hP h
  change η K A*c+(T-RShift) =
    originalCobleActualGammaA_translated_finite_correction_value K shift (A*H)
  calc
    _ = (η K A*c+(T-R₀))+(R₀-RShift) := by ring
    _ = originalCobleActualGammaA_finite_correction_value K (A*H)+(R₀-RShift) :=
      congrArg (fun x : RatFunc K => x+(R₀-RShift)) hOld
    _ = _ := by
      change η K (A*H)/(η K (P K))^2-R₀+(R₀-RShift) =
        η K (A*H)/(η K (P K))^2-RShift
      ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
