import EPIPaperISexticOriginalCoblePlaneSexticMul
import EPIPaperISexticOriginalCoblePlaneChartSexticKernel

/-! On the three actual plane standard opens, the actual multiplication
by the homogeneous sextic sends the negative frame 1/Yᵢ^(6-d) to
the positive frame Yᵢ^d times the actual structure coefficient F/Yᵢ⁶.
The original range 0 ≤ ϖ ≤ 5 is included. No completion or divisor
identification is built into this coefficient calculation. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev originalCoblePlaneFrameOpen (i : Fin 3) : (Proj (planeGrade K)).Opens :=
  Proj.basicOpen (planeGrade K) (planeY K i)

private theorem chart_pow_degree (i : Fin 3) (d : ℕ) :
    (planeY K i)^d ∈ planeGrade K d := by
  simpa only [Nat.nsmul_eq_mul, mul_one] using SetLike.pow_mem_graded d (planeY_grade K i)

private theorem chart_le_away_pow (i : Fin 3) (d : ℕ) :
    originalCoblePlaneFrameOpen K i ≤ Proj.basicOpen (planeGrade K) ((planeY K i)^d) := by
  by_cases hd : d = 0
  · simp only [hd, pow_zero, Proj.basicOpen_one, le_top]
  · exact (Proj.basicOpen_pow (planeGrade K) (planeY K i) d (Nat.pos_of_ne_zero hd)).symm.le

def originalCoblePlanePositiveFrame (i : Fin 3) (d : ℕ) :
    Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), originalCoblePlaneFrameOpen K i) :=
  Proj.toTwistingSheaf (planeGrade K) rfl (originalCoblePlaneFrameOpen K i)
    ⟨(planeY K i)^d, chart_pow_degree K i d⟩

def originalCoblePlaneNegativeFrame (i : Fin 3) (d : ℕ) :
    Γ(Proj.twistingSheaf (planeGrade K) (-(d : ℤ)), originalCoblePlaneFrameOpen K i) :=
  Proj.twistingSheaf.const (𝒜 := planeGrade K) (i := d) (j := 0)
    (show (0 : ℤ) = (d : ℤ) + -(d : ℤ) from (add_neg_cancel _).symm)
    1 ((planeY K i)^d) SetLike.GradedOne.one_mem (chart_pow_degree K i d)
    (originalCoblePlaneFrameOpen K i) (chart_le_away_pow K i d)

def originalCoblePlaneSexticCoefficient (i : Fin 3) :
    Γ(Proj (planeGrade K), originalCoblePlaneFrameOpen K i) :=
  Proj.awayToSection (planeGrade K) (planeY K i) (originalCoblePlaneChartSextic K i)

/-- The actual prime-complement submonoid at the point of the original
Proj open, with the true homogeneous prime widget supplied explicitly. -/
abbrev originalCoblePlaneFrameDenMonoid (i : Fin 3) (x : originalCoblePlaneFrameOpen K i) :
    Submonoid (SexticPlanePoly K) :=
  @Ideal.primeCompl (SexticPlanePoly K) (inferInstance : Semiring (SexticPlanePoly K))
    x.val.asHomogeneousIdeal.toIdeal x.val.isPrime

abbrev originalCoblePlaneFrameLocal (i : Fin 3) (x : originalCoblePlaneFrameOpen K i) :=
  Localization (originalCoblePlaneFrameDenMonoid K i x)

def originalCoblePlaneFrameDen (i : Fin 3) (d : ℕ) (x : originalCoblePlaneFrameOpen K i) :
    originalCoblePlaneFrameDenMonoid K i x :=
  ⟨(planeY K i)^d, chart_le_away_pow K i d x.property⟩

theorem originalCoblePlanePositiveFrame_value (i : Fin 3) (d : ℕ) (x : originalCoblePlaneFrameOpen K i) :
    (originalCoblePlanePositiveFrame K i d).val x =
      (Localization.mk ((planeY K i)^d) 1 : originalCoblePlaneFrameLocal K i x) :=
  Proj.toTwistingSheaf_apply_apply (𝒜 := planeGrade K) (j := d) rfl
    (originalCoblePlaneFrameOpen K i) ⟨_, chart_pow_degree K i d⟩ x

theorem originalCoblePlaneNegativeFrame_value (i : Fin 3) (d : ℕ) (x : originalCoblePlaneFrameOpen K i) :
    (originalCoblePlaneNegativeFrame K i d).val x =
      (Localization.mk 1 (originalCoblePlaneFrameDen K i d x) : originalCoblePlaneFrameLocal K i x) := rfl

theorem originalCoblePlaneSexticCoefficient_value (i : Fin 3) (x : originalCoblePlaneFrameOpen K i) :
    ((originalCoblePlaneSexticCoefficient K i).val x).val =
      (Localization.mk (literalSexticImplicitEquation K) (originalCoblePlaneFrameDen K i 6 x) :
        originalCoblePlaneFrameLocal K i x) :=
  Proj.val_awayToSection_mk_apply (𝒜 := planeGrade K) (planeY_grade K i) 6
    (literalSexticImplicitEquation K) (literalSexticImplicitEquation_homogeneous K) x

end EPIPaperISexticProj
