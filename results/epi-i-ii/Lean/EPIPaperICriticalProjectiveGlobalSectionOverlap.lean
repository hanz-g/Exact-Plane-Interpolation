import EPIPaperICriticalProjectiveX0WeightFrame
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen

/-! The actual polynomial-projective overlap. Fractions of one actual
O(D) section on two real standard opens satisfy a literal polynomial
cross-multiplication equation, even over a ring with nilpotents. -/
namespace EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (R : Type u) [CommRing R]

abbrev baseOpen (i : Fin 3) : (Proj (planeGrading R)).Opens :=
  Proj.basicOpen (planeGrading R) (X i)

theorem baseCoord_degree (i : Fin 3) : (X i : MvPolynomial (Fin 3) R) ∈ planeGrading R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)

theorem baseCoord_pow_degree (i : Fin 3) (k : ℕ) :
    (X i : MvPolynomial (Fin 3) R) ^ k ∈ planeGrading R (k * 1) := by
  simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded k (baseCoord_degree R i)

theorem baseOpen_le_power (i : Fin 3) (k : ℕ) :
    baseOpen R i ≤ Proj.basicOpen (planeGrading R) ((X i) ^ k) :=
  fun x hx hp ↦ hx (x.isPrime.mem_of_pow_mem k hp)

def actualRestriction {D : ℤ} (s : Γ(Proj.twistingSheaf (planeGrading R) D, ⊤)) (i : Fin 3) :
    Γ(Proj.twistingSheaf (planeGrading R) D, baseOpen R i) :=
  (Proj.twistingSheaf (planeGrading R) D).presheaf.map (homOfLE le_top).op s

def actualFraction {D : ℤ} (i : Fin 3) {k n : ℕ} (h : (n : ℤ) = (k * 1 : ℕ) + D)
    (F : planeGrading R n) : Γ(Proj.twistingSheaf (planeGrading R) D, baseOpen R i) :=
  Proj.twistingSheaf.const h F.val (X i ^ k) F.property (baseCoord_pow_degree R i k)
    (baseOpen R i) (baseOpen_le_power R i k)

theorem actualRestriction_exists_fraction {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading R) D, ⊤)) (i : Fin 3) :
    ∃ (k n : ℕ) (h : (n : ℤ) = (k * 1 : ℕ) + D) (F : planeGrading R n),
      actualRestriction R s i = actualFraction R i h F := by
  obtain ⟨k, n, h, f, hf, he⟩ :=
    Proj.twistingSheaf.exists_eq_const_basicOpen
      (baseCoord_degree R i) Nat.zero_lt_one (actualRestriction R s i)
  exact ⟨k, n, h, ⟨f, hf⟩, he⟩

theorem actual_section_fraction_cross_multiplication {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading R) D, ⊤))
    (i j : Fin 3) {a b n m : ℕ}
    (hi : (n : ℤ) = (a * 1 : ℕ) + D) (hj : (m : ℤ) = (b * 1 : ℕ) + D)
    (F : planeGrading R n) (G : planeGrading R m)
    (hF : actualRestriction R s i = actualFraction R i hi F)
    (hG : actualRestriction R s j = actualFraction R j hj G) :
    X j ^ b * F.val = X i ^ a * G.val := by
  let W := Proj.basicOpen (planeGrading R) ((X i : MvPolynomial (Fin 3) R) * X j)
  have hw : W ≤ baseOpen R i ⊓ baseOpen R j :=
    (Proj.basicOpen_mul (planeGrading R) (X i) (X j)).le
  have hI := HomogeneousIdeal.mem_irrelevant_of_mem (planeGrading R) two_pos
    (SetLike.mul_mem_graded (baseCoord_degree R i) (baseCoord_degree R j))
  have e : (Proj.twistingSheaf (planeGrading R) D).presheaf.map (homOfLE (hw.trans inf_le_left)).op
      (actualRestriction R s i) =
    (Proj.twistingSheaf (planeGrading R) D).presheaf.map (homOfLE (hw.trans inf_le_right)).op
      (actualRestriction R s j) := Proj.twistingSheaf.ext fun _ ↦ rfl
  rw [hF, hG, actualFraction, actualFraction, Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.res_const, Proj.twistingSheaf.const_eq_const_iff hI] at e
  obtain ⟨q, hq⟩ := e
  exact sub_eq_zero.mp ((((MvPolynomial.isRegular_X (n := i) (R := R)).mul
    (MvPolynomial.isRegular_X (n := j) (R := R))).pow q).left.mul_left_eq_zero_iff.mp hq)

end
end EPIPaperI.CriticalProjectiveGlobalSectionOverlap
