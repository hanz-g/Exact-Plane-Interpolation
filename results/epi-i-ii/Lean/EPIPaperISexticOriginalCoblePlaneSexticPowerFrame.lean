import EPIPaperISexticOriginalCoblePlaneSexticPowerMul
import EPIThinProjTwistLocalFrame
import EPIPaperISexticOriginalCoblePlaneSexticFrameInputs

/-! The standard-coordinate frame of the original Proj twisting
modules reads the actual F^q arrow as F^q / Y_i^(6q). -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

private abbrev U (i : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K i)

/-- Exactly the q-th power of the already checked scalar section
for the original sextic ideal on this same chart. -/
abbrev originalCoblePlaneSexticPowerChartCoefficient (q : ℕ) (i : Fin 3) :
    Γ(Proj (planeGrade K), U K i) :=
  originalCoblePlaneSexticCoefficient K i ^ q

private theorem originalCoblePlaneSexticPowerChartCoefficient_value (q : ℕ) (i : Fin 3)
    (x : U K i) :
    ((originalCoblePlaneSexticPowerChartCoefficient K q i).val x).val =
      (Localization.mk (literalSexticImplicitEquation K ^ q)
        (originalCoblePlaneFrameDen K i 6 x ^ q) : originalCoblePlaneFrameLocal K i x) :=
  (congrArg HomogeneousLocalization.val
    (Proj.pow_apply (planeGrade K) (originalCoblePlaneSexticCoefficient K i) x q)).trans
    ((HomogeneousLocalization.val_pow _ _).trans
      ((congrArg (fun z : originalCoblePlaneFrameLocal K i x => z ^ q)
        (originalCoblePlaneSexticCoefficient_value K i x)).trans
        (Localization.mk_pow q (literalSexticImplicitEquation K)
          (originalCoblePlaneFrameDen K i 6 x))))

private abbrev frame (i : Fin 3) (n : ℤ) :
    Γ(Proj.twistingSheaf (planeGrade K) n,U K i) :=
  Proj.twistingSheaf.epiThinChartGenerator n (planeY K i) (planeY_grade K i) (U K i) le_rfl

private theorem frame_value_of_nonnegative (i : Fin 3) (e : ℤ) (he : 0 ≤ e) (x : U K i) :
    (frame K i e).val x =
      (Localization.mk (planeY K i ^ e.toNat) 1 : originalCoblePlaneFrameLocal K i x) := by
  have hz : (-e).toNat = 0 := by omega
  refine (Proj.twistingSheaf.epiThinChartGenerator_apply e (planeY K i)
    (planeY_grade K i) (U K i) le_rfl x).trans ?_
  exact congrArg (Localization.mk (planeY K i ^ e.toNat))
    (Subtype.ext (show planeY K i ^ (-e).toNat = 1 from by rw [hz,pow_zero]))

private theorem compare_fracs {A : Type u} [CommRing A] {S : Submonoid A}
    (y f : A) (e n : ℕ) (a : S) (ha : (a : A) = y^n) :
    Localization.mk (y^e) (1 : S) * Localization.mk f (1 : S) =
      Localization.mk f a * Localization.mk (y^(e+n)) (1 : S) := by
  rw [Localization.mk_mul, Localization.mk_mul, one_mul, mul_one]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change (a : A) * (y^e * f) = 1 * (f * y^(e+n))
  rw [ha,pow_add,one_mul]
  ring

/-- In the genuine standard chart frame, the original F^q morphism
acts on the frame by the original homogeneous degree-zero fraction. -/
theorem originalCoblePlaneSexticPowerMul_on_standard_frame (q e : ℕ) (i : Fin 3) :
    (originalCoblePlaneSexticPowerMul K q (e : ℤ)).app (U K i) (frame K i (e : ℤ)) =
      originalCoblePlaneSexticPowerChartCoefficient K q i •
        frame K i ((e : ℤ) + ((6*q : ℕ) : ℤ)) := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [originalCoblePlaneSexticPowerMul_value, Proj.twistingSheaf.smul_apply,
    originalCoblePlaneSexticPowerChartCoefficient_value,
    frame_value_of_nonnegative K i (e : ℤ) (by omega) x,
    frame_value_of_nonnegative K i ((e : ℤ) + ((6*q : ℕ) : ℤ)) (by omega) x]
  have h : ((e : ℤ) + ((6*q : ℕ) : ℤ)).toNat = e + 6*q := by omega
  rw [Int.toNat_natCast,h]
  exact compare_fracs (planeY K i) (literalSexticImplicitEquation K ^ q) e (6*q)
    (originalCoblePlaneFrameDen K i 6 x ^ q) (by
      change (planeY K i ^ 6)^q = planeY K i ^ (6*q)
      exact (pow_mul (planeY K i) 6 q).symm)

end EPIPaperISexticProj
