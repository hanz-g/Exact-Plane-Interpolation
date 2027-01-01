import EPIPaperIActualPlaneInfinityLead
import EPIPaperIActualPlaneChartZeroTwistFrame

/-! Construct a section of the *original* degree-D twist from an actual
X₀-chart polynomial of degree ≤ D, and read its original coefficient.
No blowup or weighted ideal is defined here. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneFixedDegreeSection

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.Fractions
open EPIPaperI.ActualPlaneChartZero.Equivalence
open EPIPaperI.ActualPlaneChartZero.FractionNormalization
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.ActualPlaneInfinityLead

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The extra X₀ power normalizes the canonical homogenization to the
specified degree, including P=0 and D=0. -/
def fixedHomogenization (D : ℕ) (P : Poly₂ K) : Poly₃ K :=
  (planeX₀ K) ^ (D - P.totalDegree) * clearedHomogenization K P

theorem fixedHomogenization_mem (D : ℕ) (P : Poly₂ K) (hP : P.totalDegree ≤ D) :
    fixedHomogenization K D P ∈ grade K D := by
  have hPow : (planeX₀ K) ^ (D - P.totalDegree) ∈ grade K (D - P.totalDegree) := by
    simpa only [Nat.nsmul_eq_mul, mul_one] using
      SetLike.pow_mem_graded (D - P.totalDegree) (planeX₀_degree K)
  have hF : fixedHomogenization K D P ∈ grade K (D - P.totalDegree + P.totalDegree) :=
    SetLike.mul_mem_graded hPow (clearedHomogenization_mem K P)
  exact Eq.mp (congrArg (fun i : ℕ => fixedHomogenization K D P ∈ grade K i)
    (Nat.sub_add_cancel hP)) hF

theorem evaluate_fixedHomogenization (D : ℕ) (P : Poly₂ K) :
    coordinateEvaluation K (fixedHomogenization K D P) = P := by
  have hX : coordinateEvaluation K (planeX₀ K) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  rw [fixedHomogenization, map_mul, map_pow, hX, one_pow, one_mul,
    evaluate_zero_clearedHomogenization]

/-- Uniqueness among the genuine homogeneous representatives in fixed grade.
This does not claim that every section of O(D) has such a representative. -/
theorem homogeneous_eq_of_same_original_coefficient (D : ℕ)
    (F G : Poly₃ K) (hF : F ∈ grade K D) (hG : G ∈ grade K D)
    (h : coordinateEvaluation K F = coordinateEvaluation K G) : F = G := by
  have hCompare : dehomogenize K (homogeneousFraction K D F hF) =
      dehomogenize K (homogeneousFraction K D G hG) :=
    (dehomogenize_homogeneousFraction K D F hF).trans
      (h.trans (dehomogenize_homogeneousFraction K D G hG).symm)
  have hFraction : homogeneousFraction K D F hF = homogeneousFraction K D G hG :=
    (chartRingEquiv K).injective hCompare
  have hI : Function.Injective (algebraMap (Poly₃ K) (locRing K)) :=
    IsLocalization.injective (locRing K)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero (R := K) (0 : Fin 3)))
  have hProduct := congrArg (fun z : chartRing K =>
    z.val * (algebraMap (Poly₃ K) (locRing K) (x₀ K)) ^ D) hFraction
  exact hI ((homogeneousFraction_clear_X₀ K D F hF).symm.trans
    (hProduct.trans (homogeneousFraction_clear_X₀ K D G hG)))

/-- A genuine section of the original O(D), from the proposed affine coefficient. -/
def sectionFromBounded (D : ℕ) (P : Poly₂ K) (hP : P.totalDegree ≤ D) :
    Γ(Proj.twistingSheaf (grade K) (D : ℤ), ⊤) :=
  Proj.toTwistingSheaf (grade K) (rfl : (D : ℤ) = (D : ℤ)) ⊤
    ⟨fixedHomogenization K D P, fixedHomogenization_mem K D P hP⟩

def originalX₀Coefficient (D : ℕ) (P : Poly₂ K) (hP : P.totalDegree ≤ D) :
    Γ(originalPlane K, originalOpen K) :=
  frameCoefficient K D (fixedHomogenization K D P) (fixedHomogenization_mem K D P hP)

/-- The actual restriction of the constructed section is the actual
coefficient times the original O(D) frame on D₊(X₀). -/
theorem sectionFromBounded_restrict_X₀ (D : ℕ) (P : Poly₂ K) (hP : P.totalDegree ≤ D) :
    (Proj.twistingSheaf (grade K) (D : ℤ)).presheaf.map
      (homOfLE (show originalOpen K ≤ ⊤ from le_top)).op (sectionFromBounded K D P hP) =
      originalX₀Coefficient K D P hP • x₀Frame K D :=
  homogeneous_restriction_eq_frame K D (fixedHomogenization K D P)
    (fixedHomogenization_mem K D P hP)

/-- The literal coefficient readback uses the existing actual Scheme
parameterization, the canonical Γ-Spec iso, and the same K and variables. -/
theorem sectionFromBounded_originalCoefficient_appLE (D : ℕ) (P : Poly₂ K) (hP : P.totalDegree ≤ D) :
    ((parameterization K).appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom
      (originalX₀Coefficient K D P hP) = (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom P :=
  (frameCoefficient_appLE K D (fixedHomogenization K D P)
    (fixedHomogenization_mem K D P hP)).trans
      (congrArg (fun f : Poly₂ K => (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom f)
        (evaluate_fixedHomogenization K D P))

end
end EPIPaperI.ActualPlaneFixedDegreeSection
