import EPIPaperISexticOriginalCobleDVRSecondGammaACommonPolynomialRead
import EPIPaperISexticOriginalCobleOriginalGammaActualCoframeOverlap
import EPIPaperISexticOriginalCobleGammaNativeBinaryDegreeTransition

/-! The actual affine Γ_A overlap reads the finite conductor polynomial,
its A-form and both literal reciprocal coordinates in the same native
centre quotient. These are precisely the scalars used by the moving
coframe on the conductor complement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private def AZ : SrcZ K := Away.mk (grade K) (coordZ_grade K) 6 (formA K)
  (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using formA_grade K)

private theorem actual_AZ_dehom : zEval K (AZ K)=(Polynomial.X : K[X])^2 := by
  let E := zEvalPolynomial K
  have hZ : E (coordZ K)=1 := zEvalPolynomial_denom K
  have hX : E (coordX K)=(Polynomial.X : K[X]) :=
    MvPolynomial.aeval_X (paramCoords (Polynomial.X : K[X])) (0 : Fin 2)
  have hUnit : IsUnit (E (coordZ K)) := hZ.symm ▸ isUnit_one
  have hU : hUnit.unit=1 := Units.ext (hUnit.unit_spec.trans hZ)
  have hl : zEval K (AZ K)=E (formA K)*(↑((hUnit.unit^6)⁻¹) : K[X]) :=
    Away.lift_mk (𝒜 := grade K) E.toRingHom hUnit (coordZ_grade K) 6 (formA K)
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using formA_grade K)
  rw [hl,hU]
  simp only [one_pow,inv_one,Units.val_one,mul_one,formA,map_mul,map_pow,hX,hZ]

private theorem actual_AZ_read_in_A :
    zToA K (AZ K)=originalCobleCoframeFormFiniteA K := by
  obtain ⟨p,hp⟩ := zPoly_surjective K (AZ K)
  have hd : zEval K (zPoly K p)=p := DFunLike.congr_fun (zEval_zPoly K) p
  have hP : p=(Polynomial.X : K[X])^2 :=
    hd.symm.trans ((congrArg (zEval K) hp).trans (actual_AZ_dehom K))
  have h : zToA K (AZ K)=actualAChartXZPolynomial K ((Polynomial.X : K[X])^2) :=
    congrArg (zToA K) (hp.symm.trans (congrArg (zPoly K) hP))
  exact h.trans ((map_pow (actualAChartXZPolynomial K) _ _).trans
    ((congrArg (·^2) (actualAChartXZPolynomial_X K)).trans (param_A _ _).symm))

variable [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev X (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (X K i)
omit [CharZero K] [IsAlgClosed K] in
private theorem hx (i : Fin 2) : X K i∈grade K 1 := MvPolynomial.isHomogeneous_X _ _

theorem originalCobleDVRSecondGammaACommonFiniteAxisCoefficients
    (U : (Y K v).affineOpens) (r : SrcA K →+* D K v U)
    (hr : Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K =
      originalCobleDVRSecondCenterAffineChart K v U)
    (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V) (hZ : V≤Z K 1) :
    let σ := originalCobleDVRSecondAxisNativeRead K v U V hV
    let P₀ := originalCobleGammaBinaryHomogeneousCoeff K 1 20
      (originalCobleGammaBranchPolynomialHomogeneous K) (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hZ
    let A₀ := originalCobleGammaBinaryHomogeneousCoeff K 1 6 (formA K) (formA_grade K) V hZ
    σ P₀=r (originalCobleCoframePolyFiniteA K) ∧
      σ A₀=r (originalCobleCoframeFormFiniteA K) ∧
      originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ Polynomial.X=r (aChartT K) := by
  have hP := originalCobleDVRSecondAxisNativeChartRead_from_actual_GammaA K v U r hr V hV hZ
    (originalCobleGammaP20_Z_degreeZero K)
  have hA := originalCobleDVRSecondAxisNativeChartRead_from_actual_GammaA K v U r hr V hV hZ (AZ K)
  have hy := originalCobleDVRSecondAxisNativePolyRead_from_actual_GammaA K v U r hr V hV hZ Polynomial.X
  exact ⟨hP.trans (congrArg r (originalCobleGammaP20_dehom_readback_on_A K)),
    hA.trans (congrArg r (actual_AZ_read_in_A K)),
    hy.trans (congrArg r (actualAChartXZPolynomial_X K))⟩

theorem originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V)
    (i : Fin 2) (hi : V≤Z K i) :
    originalCobleDVRSecondAxisNativePolyRead K v U V hV i hi Polynomial.X =
      originalCobleDVRSecondAxisNativeRead K v U V hV
        (originalCobleGammaBinaryHomogeneousCoeff K i 1 (X K i.rev) (hx K i.rev) V hi) := by
  let σ := originalCobleDVRSecondAxisNativeChartRead K v U V hV i hi
  change σ (standardBinaryHomogenizeChart K i Polynomial.X) =
    σ (TauCeti.MvPolynomial.awayXRatio (R := K) i i.rev)
  exact congrArg σ (Polynomial.eval₂_X _ _)

theorem originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V)
    (hX : V≤Z K 0) (hZ : V≤Z K 1) :
    originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX Polynomial.X *
      originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ Polynomial.X = 1 := by
  let σ := originalCobleDVRSecondAxisNativeRead K v U V hV
  let x := originalCobleGammaBinaryHomogeneousCoeff K 0 1 (X K 1) (hx K 1) V hX
  let y := originalCobleGammaBinaryHomogeneousCoeff K 1 1 (X K 0) (hx K 0) V hZ
  let b := originalCobleGammaBinaryHomogeneousCoeff K 0 1 (X K 0) (hx K 0) V hX
  have hself : b=1 := by
    change (S K).presheaf.map (homOfLE hX).op (Proj.awayToSection (grade K) (X K 0)
      (TauCeti.MvPolynomial.awayXRatio (R := K) 0 0))=1
    rw [TauCeti.MvPolynomial.awayXRatio_self,map_one,map_one]
  have hb : b=x^1*y := originalCobleGammaBinary_actual_degree_transition K 1 (X K 0) (hx K 0) V hX hZ
  have hxy : x*y=1 := (congrArg (fun z : Γ(S K,V) => z*y) (pow_one x)).symm.trans (hb.symm.trans hself)
  have hx' : originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX Polynomial.X=σ x :=
    originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient K v U V hV 0 hX
  have hy' : originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ Polynomial.X=σ y :=
    originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient K v U V hV 1 hZ
  exact (congrArg₂ (· * ·) hx' hy').trans ((map_mul σ _ _).symm.trans ((congrArg σ hxy).trans (map_one σ)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
