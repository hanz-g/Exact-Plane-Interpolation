import EPIPaperISexticOriginalAxisExactDehom
import EPIPaperISexticOriginalPrincipalKernel
import EPIPaperISexticOriginalY0NamedChartScheme
import EPIPaperISexticOriginalBCQuotientChartFactor

/-! Actual B/C affine charts of the same original closed immersion. The
axis coordinates are specifically s=Y₀/Yᵢ and t=Yⱼ/Yᵢ, in that order. -/
noncomputable section
open HomogeneousLocalization AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (b : Bool)

def literalOriginalAxisPlaneWrite : AffPlane K →ₐ[K] PlaneChart K (literalOriginalAxisDen b) :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    EPIPaperISexticChartNorm.awayXRatio (R := K) (literalOriginalAxisDen b)
      (if i = 0 then 0 else literalOriginalAxisOther b))

def literalOriginalAxisPlaneRead : PlaneChart K (literalOriginalAxisDen b) →ₐ[K] AffPlane K :=
  normLift (literalOriginalAxisDehom K b) (literalOriginalAxisDen b)
    (literalOriginalAxisDehom_den K b)

private theorem literalOriginalAxisPlaneRead_write :
    (literalOriginalAxisPlaneRead K b).comp (literalOriginalAxisPlaneWrite K b) =
      AlgHom.id K (AffPlane K) := by
  apply MvPolynomial.algHom_ext
  intro i
  change literalOriginalAxisPlaneRead K b (literalOriginalAxisPlaneWrite K b (MvPolynomial.X i)) =
    MvPolynomial.X i
  let f : Fin 2 → PlaneChart K (literalOriginalAxisDen b) := fun j =>
    EPIPaperISexticChartNorm.awayXRatio (R := K) (literalOriginalAxisDen b)
      (if j = 0 then 0 else literalOriginalAxisOther b)
  let j : Fin 3 := if i = 0 then 0 else literalOriginalAxisOther b
  have hwrite : literalOriginalAxisPlaneWrite K b (MvPolynomial.X i) = f i :=
    MvPolynomial.aeval_X (R := K) f i
  have hread : literalOriginalAxisPlaneRead K b (f i) =
      literalOriginalAxisDehom K b (MvPolynomial.X j) :=
    normLift_ratio (literalOriginalAxisDehom K b) (literalOriginalAxisDen b) j
      (literalOriginalAxisDehom_den K b)
  have hvar : literalOriginalAxisDehom K b (MvPolynomial.X j) = MvPolynomial.X i := by
    rcases ((show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i) with rfl | rfl
    · exact literalOriginalAxisDehom_Y0 K b
    · exact literalOriginalAxisDehom_other K b
  exact (congrArg (fun z : PlaneChart K (literalOriginalAxisDen b) =>
    literalOriginalAxisPlaneRead K b z) hwrite).trans (hread.trans hvar)

private theorem literalOriginalAxisWrite_comp_dehom :
    (literalOriginalAxisPlaneWrite K b).comp (literalOriginalAxisDehom K b) =
      normMap K (literalOriginalAxisDen b) := by
  apply MvPolynomial.algHom_ext
  intro j
  change literalOriginalAxisPlaneWrite K b (literalOriginalAxisDehom K b (planeY K j)) =
    normMap K (literalOriginalAxisDen b) (MvPolynomial.X j)
  have hx (j : Fin 3) : normMap K (literalOriginalAxisDen b) (MvPolynomial.X j) =
      EPIPaperISexticChartNorm.awayXRatio (R := K) (literalOriginalAxisDen b) j :=
    MvPolynomial.aeval_X _ _
  rw [hx]
  have h0 : literalOriginalAxisPlaneWrite K b (MvPolynomial.X (0 : Fin 2)) =
      EPIPaperISexticChartNorm.awayXRatio (R := K) (literalOriginalAxisDen b) 0 :=
    MvPolynomial.aeval_X _ _
  have h1 : literalOriginalAxisPlaneWrite K b (MvPolynomial.X (1 : Fin 2)) =
      EPIPaperISexticChartNorm.awayXRatio (R := K) (literalOriginalAxisDen b) (literalOriginalAxisOther b) :=
    MvPolynomial.aeval_X _ _
  have hj : j = 0 ∨ j = literalOriginalAxisDen b ∨ j = literalOriginalAxisOther b := by
    cases b
    · exact ((show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j)
    · rcases ((show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  rcases hj with rfl | rfl | rfl
  · rw [literalOriginalAxisDehom_Y0]
    exact h0
  · rw [literalOriginalAxisDehom_den, map_one]
    exact (EPIPaperISexticChartNorm.awayXRatio_self (R := K) (literalOriginalAxisDen b)).symm
  · rw [literalOriginalAxisDehom_other]
    exact h1

theorem literalOriginalAxisPlaneRead_write_apply (p : AffPlane K) :
    literalOriginalAxisPlaneRead K b (literalOriginalAxisPlaneWrite K b p) = p :=
  DFunLike.congr_fun (literalOriginalAxisPlaneRead_write K b) p

theorem literalOriginalAxisPlaneWrite_surjective :
    Function.Surjective (literalOriginalAxisPlaneWrite K b) := by
  intro z
  obtain ⟨p, hp⟩ := normMap_surjective K (literalOriginalAxisDen b) z
  exact ⟨literalOriginalAxisDehom K b p,
    (DFunLike.congr_fun (literalOriginalAxisWrite_comp_dehom K b) p).trans hp⟩

theorem literalOriginalAxisPlaneWrite_read (z : PlaneChart K (literalOriginalAxisDen b)) :
    literalOriginalAxisPlaneWrite K b (literalOriginalAxisPlaneRead K b z) = z := by
  obtain ⟨p, rfl⟩ := literalOriginalAxisPlaneWrite_surjective K b z
  have h : literalOriginalAxisPlaneRead K b (literalOriginalAxisPlaneWrite K b p) = p :=
    DFunLike.congr_fun (literalOriginalAxisPlaneRead_write K b) p
  exact congrArg (literalOriginalAxisPlaneWrite K b) h

theorem literalOriginalAxisPlaneRead_mk (n : ℕ) (p : SexticPlanePoly K)
    (hp : p ∈ planeGrade K (n • (1 : ℕ))) :
    literalOriginalAxisPlaneRead K b
      (Away.mk (planeGrade K) (planeY_grade K (literalOriginalAxisDen b)) n p hp) =
      literalOriginalAxisDehom K b p := by
  let φ := (literalOriginalAxisDehom K b).toRingHom
  have hφ : φ (planeY K (literalOriginalAxisDen b)) = 1 := literalOriginalAxisDehom_den K b
  let hu : IsUnit (φ (planeY K (literalOriginalAxisDen b))) :=
    hφ ▸ (isUnit_one : IsUnit (1 : AffPlane K))
  have hU : hu.unit = 1 := Units.ext ((IsUnit.unit_spec hu).trans hφ)
  change Away.lift (planeGrade K) φ hu
    (Away.mk (planeGrade K) (planeY_grade K (literalOriginalAxisDen b)) n p hp) = φ p
  rw [Away.lift_mk, hU, one_pow, inv_one]
  change φ p * ((1 : (AffPlane K)ˣ) : AffPlane K) = φ p
  have hcoe : ((1 : (AffPlane K)ˣ) : AffPlane K) = (1 : AffPlane K) := rfl
  exact (congrArg (fun u : AffPlane K => φ p * u) hcoe).trans (mul_one (φ p))

abbrev LiteralOriginalAxisNamedChart :=
  LiteralSexticNamedTargetChart K (literalOriginalAxisDen b)

def literalOriginalAxisPolynomialToChart : AffPlane K →+* LiteralOriginalAxisNamedChart K b :=
  (literalSexticGradedChartQuotient K (literalOriginalAxisDen b)).comp
    (literalOriginalAxisPlaneWrite K b).toRingHom

theorem literalOriginalAxisPolynomialToChart_surjective :
    Function.Surjective (literalOriginalAxisPolynomialToChart K b) :=
  (literalSexticGradedChartQuotient_surjective K (literalOriginalAxisDen b)).comp
    (literalOriginalAxisPlaneWrite_surjective K b)

theorem literalOriginalAxisChart_overPlane :
    Proj.awayι (literalSexticQuotientPiece K)
      (literalSexticGradedQuotientHom K (planeY K (literalOriginalAxisDen b)))
      ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K (literalOriginalAxisDen b)))
      Nat.zero_lt_one ≫ literalSexticOriginalQuotientToPlane K =
        Spec.map (CommRingCat.ofHom (literalSexticGradedChartQuotient K (literalOriginalAxisDen b))) ≫
          Proj.awayι (planeGrade K) (planeY K (literalOriginalAxisDen b))
            (planeY_grade K (literalOriginalAxisDen b)) Nat.zero_lt_one :=
  Proj.awayι_comp_map (literalSexticGradedQuotientHom K) (EPIPaperISexticProj.quotientIrrelevant K)
    Nat.zero_lt_one (planeY K (literalOriginalAxisDen b)) (planeY_grade K (literalOriginalAxisDen b))

end EPIPaperISexticProj
