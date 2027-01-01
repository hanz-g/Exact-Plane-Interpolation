import EPIPaperISexticRatFuncAffineCore
import EPIPaperISexticChartNormalization
import Mathlib.RingTheory.Localization.Basic

/-! Paper I §13.6. The A chart with coordinate X/Z and the restriction of the rational-indeterminate point. -/
noncomputable section
open AlgebraicGeometry HomogeneousLocalization
open scoped Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

section Normalize
variable {K D σ : Type*} [CommRing K] [CommRing D] [Algebra K D]

abbrev Std (K σ : Type*) [CommRing K] (i : σ) :=
  Away (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X i)

def normMap (K : Type*) [CommRing K] {σ : Type*} (i : σ) :
    MvPolynomial σ K →ₐ[K] Std K σ i :=
  MvPolynomial.aeval (EPIPaperISexticChartNorm.awayXRatio (R := K) i)

theorem normMap_surjective (K : Type*) [CommRing K] {σ : Type*} (i : σ) :
    Function.Surjective (normMap K i) := by
  have h := EPIPaperISexticChartNorm.adjoin_range_awayXRatio (R := K) i
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact (AlgHom.range_eq_top _).1 h

def normLift (φ : MvPolynomial σ K →ₐ[K] D) (i : σ)
    (hi : φ (MvPolynomial.X i) = 1) : Std K σ i →ₐ[K] D where
  __ := Away.lift (MvPolynomial.homogeneousSubmodule σ K) φ.toRingHom (hi ▸ isUnit_one)
  commutes' a := by
    change Away.lift (MvPolynomial.homogeneousSubmodule σ K) φ.toRingHom
        (hi ▸ isUnit_one)
        (algebraMap (MvPolynomial.homogeneousSubmodule σ K 0) (Std K σ i)
          (algebraMap K (MvPolynomial.homogeneousSubmodule σ K 0) a)) =
      algebraMap K D a
    rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact φ.commutes a

theorem normLift_comp (φ : MvPolynomial σ K →ₐ[K] D) (i : σ)
    (hi : φ (MvPolynomial.X i) = 1) : (normLift φ i hi).comp (normMap K i) = φ := by
  apply AlgHom.ext
  intro p
  exact DFunLike.congr_fun (EPIPaperISexticChartNorm.lift_comp_aeval_awayXRatio φ.toRingHom i hi) p

theorem normLift_ratio (φ : MvPolynomial σ K →ₐ[K] D) (i j : σ)
    (hi : φ (MvPolynomial.X i) = 1) :
    normLift φ i hi (EPIPaperISexticChartNorm.awayXRatio i j) = φ (MvPolynomial.X j) := by
  have h := DFunLike.congr_fun (normLift_comp φ i hi) (MvPolynomial.X j)
  simpa only [AlgHom.comp_apply, normMap, MvPolynomial.aeval_X] using h

end Normalize

section Source
variable (K : Type*) [Field K]

abbrev SrcZ := Std K (Fin 2) (1 : Fin 2)

def zCoord : SrcZ K := EPIPaperISexticChartNorm.awayXRatio (1 : Fin 2) 0

def zPoly : K[X] →ₐ[K] SrcZ K := Polynomial.aeval (zCoord K)

def zEvalPolynomial : Poly K →ₐ[K] K[X] :=
  MvPolynomial.aeval (paramCoords (Polynomial.X : K[X]))

theorem zEvalPolynomial_denom : zEvalPolynomial K (coordZ K) = 1 := by
  simp [zEvalPolynomial, coordZ, paramCoords]

private theorem zEvalPolynomial_denom_X :
    zEvalPolynomial K (MvPolynomial.X (1 : Fin 2)) = 1 :=
  zEvalPolynomial_denom K

def zEval : SrcZ K →ₐ[K] K[X] :=
  normLift (zEvalPolynomial K) (1 : Fin 2) (zEvalPolynomial_denom_X K)

theorem zEval_zCoord : zEval K (zCoord K) = Polynomial.X := by
  calc
    _ = zEvalPolynomial K (MvPolynomial.X (0 : Fin 2)) :=
      normLift_ratio (zEvalPolynomial K) 1 0 (zEvalPolynomial_denom_X K)
    _ = _ := by simp [zEvalPolynomial, paramCoords]

theorem zEval_zPoly : (zEval K).comp (zPoly K) = AlgHom.id K K[X] := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, zPoly, Polynomial.aeval_X, zEval_zCoord, AlgHom.id_apply]

theorem zPoly_comp : (zPoly K).comp (zEvalPolynomial K) = normMap K (1 : Fin 2) := by
  apply MvPolynomial.algHom_ext
  intro j
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) j) with rfl | rfl
  · simp [zEvalPolynomial, paramCoords, zPoly, zCoord, normMap]
  · simp [zEvalPolynomial, paramCoords, zPoly, normMap]

theorem zPoly_surjective : Function.Surjective (zPoly K) := by
  intro x
  obtain ⟨p, hp⟩ := normMap_surjective K (1 : Fin 2) x
  exact ⟨zEvalPolynomial K p, (DFunLike.congr_fun (zPoly_comp K) p).trans hp⟩

def zIso : K[X] ≃ₐ[K] SrcZ K := by
  have hinv : Function.LeftInverse (zEval K) (zPoly K) := by
    intro p
    change ((zEval K).comp (zPoly K)) p = (AlgHom.id K K[X]) p
    exact DFunLike.congr_fun (zEval_zPoly K) p
  exact AlgEquiv.ofBijective (zPoly K) ⟨hinv.injective, zPoly_surjective K⟩

def zOther : Poly K := (coordX K)^2 * (coordZ K)^3

theorem coordZ_grade : coordZ K ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 1)

theorem zOther_grade : zOther K ∈ grade K 5 := by
  have hx : coordX K ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 0)
  exact SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 hx)
    (SetLike.pow_mem_graded 3 (coordZ_grade K))

theorem A_factored : formA K = coordZ K * zOther K := by
  unfold formA zOther
  ring

def zToA : SrcZ K →+* SrcA K :=
  awayMap (grade K) (zOther_grade K) (A_factored K)

theorem zLocDen_eq :
    Away.isLocalizationElem (coordZ_grade K) (zOther_grade K) = (zCoord K)^2 := by
  have homog := (MvPolynomial.mem_homogeneousSubmodule _ _).mp (zOther_grade K)
  calc
    _ = MvPolynomial.aeval
        (EPIPaperISexticChartNorm.awayXRatio (R := K) (1 : Fin 2)) (zOther K) := by
      symm
      unfold Away.isLocalizationElem
      simp only [pow_one]
      change MvPolynomial.aeval (EPIPaperISexticChartNorm.awayXRatio (R := K) (1 : Fin 2))
          (zOther K) =
        Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) K)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 1))
          5 (zOther K) (by simpa using homog)
      exact EPIPaperISexticChartNorm.aeval_awayXRatio homog (1 : Fin 2)
    _ = _ := by simp [zOther, coordX, coordZ, zCoord]

theorem AChart_localization :
    letI : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
    IsLocalization.Away (zCoord K) (SrcA K) := by
  let aZA : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  change @IsLocalization.Away (SrcZ K) _ (zCoord K) (SrcA K) _ aZA
  let t2 : SrcZ K := Away.isLocalizationElem (coordZ_grade K) (zOther_grade K)
  have h : @IsLocalization.Away (SrcZ K) _ t2 (SrcA K) _ aZA :=
    Away.isLocalization_mul (coordZ_grade K) (zOther_grade K) (A_factored K)
      (by decide : (1 : ℕ) ≠ 0)
  have ht2 : t2 = (zCoord K)^2 := zLocDen_eq K
  rw [ht2] at h
  let : Algebra (SrcZ K) (SrcA K) := aZA
  apply (IsLocalization.iff_of_le_of_exists_dvd (S := SrcA K)
    (Submonoid.powers ((zCoord K)^2)) (Submonoid.powers (zCoord K)) ?_ ?_).1 h
  · rintro _ ⟨n, rfl⟩
    exact ⟨2*n, pow_mul (zCoord K) 2 n⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨((zCoord K)^2)^n, ⟨n,rfl⟩, (zCoord K)^n, ?_⟩
    rw [← pow_add, ← pow_mul, two_mul]

/-- (D_+(A)) is the Laurent-coordinate chart of the actual global sextic. -/
def AChart_gm : SrcA K ≃+* Localization.Away (Polynomial.X : K[X]) := by
  letI : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  letI : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  let e : SrcZ K ≃+* K[X] := (zIso K).symm.toRingEquiv
  have hX : zIso K (Polynomial.X : K[X]) = zCoord K := by
    change Polynomial.aeval (zCoord K) (Polynomial.X : K[X]) = zCoord K
    exact Polynomial.aeval_X _
  have hh : e (zCoord K) = Polynomial.X := by
    change (zIso K).symm (zCoord K) = Polynomial.X
    exact (congrArg (zIso K).symm hX).symm.trans ((zIso K).symm_apply_apply _)
  have hMap : (Submonoid.powers (zCoord K)).map e.toMonoidHom =
      Submonoid.powers (Polynomial.X : K[X]) := by
    rw [Submonoid.map_powers]
    change Submonoid.powers (e (zCoord K)) = Submonoid.powers (Polynomial.X : K[X])
    rw [hh]
  exact IsLocalization.ringEquivOfRingEquiv (SrcA K)
    (Localization.Away (Polynomial.X : K[X])) e hMap

def RatZPolynomial : Poly K →ₐ[K] RatFunc K :=
  MvPolynomial.aeval (paramCoords (RatFunc.X : RatFunc K))

theorem RatZPolynomial_denom : RatZPolynomial K (coordZ K) = 1 := by
  simp [RatZPolynomial, coordZ, paramCoords]

private theorem RatZPolynomial_denom_X :
    RatZPolynomial K (MvPolynomial.X (1 : Fin 2)) = 1 :=
  RatZPolynomial_denom K

def ratZ : SrcZ K →ₐ[K] RatFunc K :=
  normLift (RatZPolynomial K) (1 : Fin 2) (RatZPolynomial_denom_X K)

theorem ratZ_comp_zPoly :
    (ratZ K).comp (zPoly K) = IsScalarTower.toAlgHom K K[X] (RatFunc K) := by
  apply Polynomial.algHom_ext
  simp [AlgHom.comp_apply, zPoly, zCoord, ratZ, normLift_ratio, RatZPolynomial,
    paramCoords, RatFunc.algebraMap_X]

theorem ratZ_injective : Function.Injective (ratZ K) := by
  intro x y h
  obtain ⟨p,rfl⟩ := zPoly_surjective K x
  obtain ⟨q,rfl⟩ := zPoly_surjective K y
  have hp := DFunLike.congr_fun (ratZ_comp_zPoly K) p
  have hq := DFunLike.congr_fun (ratZ_comp_zPoly K) q
  have e : algebraMap K[X] (RatFunc K) p = algebraMap K[X] (RatFunc K) q :=
    hp.symm.trans (h.trans hq)
  exact congrArg (zPoly K) (RatFunc.algebraMap_injective K e)

theorem literalRatPointSource_comp_z :
    (literalRatPointSource K).comp (zToA K) = (ratZ K).toRingHom := by
  let φ : Poly K →+* RatFunc K :=
    paramPolynomial (algebraMap K (RatFunc K)) RatFunc.X
  have ht : IsUnit (RatFunc.X : RatFunc K) := isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero
  have hz : IsUnit (φ (coordZ K)) :=
    (param_Z (algebraMap K (RatFunc K)) RatFunc.X).symm ▸ isUnit_one
  exact Away.lift_comp_awayMap (𝒜 := grade K) φ (zOther_grade K) (A_factored K)
    (unitA (algebraMap K (RatFunc K)) ht) hz

theorem literalRatPointSource_injective : Function.Injective (literalRatPointSource K) := by
  let : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  let : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (zCoord K))
    (SrcA K) (literalRatPointSource K)
  intro x hx
  have h' : ratZ K x = ratZ K 0 := by
    rw [map_zero, ← show literalRatPointSource K (zToA K x) = ratZ K x from
      DFunLike.congr_fun (literalRatPointSource_comp_z K) x]
    exact hx
  rw [ratZ_injective K h', map_zero]

end Source
end EPIPaperISexticProj
