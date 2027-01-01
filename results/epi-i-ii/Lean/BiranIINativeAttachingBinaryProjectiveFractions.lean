import EPIPaperICriticalProjectiveGlobalSectionOverlap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen

/-! The actual attaching projective line uses its canonical retained
binary labels, not the original plane or a chosen unrelated line.
Adapt the strict actual polynomial chart fraction identity to those
two labels. Exact ordinary twisting sheaf over the literal field. -/
namespace BiranII.NativeAttachingBinaryProjectiveFractions
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

abbrev AttachingLabels := {a : Option (Fin 2) // a ≠ none}

variable (R : Type u) [CommRing R]
abbrev attachingGrading := MvPolynomial.homogeneousSubmodule AttachingLabels R

abbrev baseOpen (i : AttachingLabels) : (Proj (attachingGrading R)).Opens :=
  Proj.basicOpen (attachingGrading R) (X i)

theorem baseCoord_degree (i : AttachingLabels) : (X i : MvPolynomial (AttachingLabels) R) ∈ attachingGrading R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)

theorem baseCoord_pow_degree (i : AttachingLabels) (k : ℕ) :
    (X i : MvPolynomial (AttachingLabels) R) ^ k ∈ attachingGrading R (k * 1) := by
  simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded k (baseCoord_degree R i)

theorem baseOpen_le_power (i : AttachingLabels) (k : ℕ) :
    baseOpen R i ≤ Proj.basicOpen (attachingGrading R) ((X i) ^ k) :=
  fun x hx hp ↦ hx (x.isPrime.mem_of_pow_mem k hp)

def actualRestriction {D : ℤ} (s : Γ(Proj.twistingSheaf (attachingGrading R) D, ⊤)) (i : AttachingLabels) :
    Γ(Proj.twistingSheaf (attachingGrading R) D, baseOpen R i) :=
  (Proj.twistingSheaf (attachingGrading R) D).presheaf.map (homOfLE le_top).op s

def actualFraction {D : ℤ} (i : AttachingLabels) {k n : ℕ} (h : (n : ℤ) = (k * 1 : ℕ) + D)
    (F : attachingGrading R n) : Γ(Proj.twistingSheaf (attachingGrading R) D, baseOpen R i) :=
  Proj.twistingSheaf.const h F.val (X i ^ k) F.property (baseCoord_pow_degree R i k)
    (baseOpen R i) (baseOpen_le_power R i k)

theorem actualRestriction_exists_fraction {D : ℤ}
    (s : Γ(Proj.twistingSheaf (attachingGrading R) D, ⊤)) (i : AttachingLabels) :
    ∃ (k n : ℕ) (h : (n : ℤ) = (k * 1 : ℕ) + D) (F : attachingGrading R n),
      actualRestriction R s i = actualFraction R i h F := by
  obtain ⟨k, n, h, f, hf, he⟩ :=
    Proj.twistingSheaf.exists_eq_const_basicOpen
      (baseCoord_degree R i) Nat.zero_lt_one (actualRestriction R s i)
  exact ⟨k, n, h, ⟨f, hf⟩, he⟩

theorem actual_section_fraction_cross_multiplication {D : ℤ}
    (s : Γ(Proj.twistingSheaf (attachingGrading R) D, ⊤))
    (i j : AttachingLabels) {a b n m : ℕ}
    (hi : (n : ℤ) = (a * 1 : ℕ) + D) (hj : (m : ℤ) = (b * 1 : ℕ) + D)
    (F : attachingGrading R n) (G : attachingGrading R m)
    (hF : actualRestriction R s i = actualFraction R i hi F)
    (hG : actualRestriction R s j = actualFraction R j hj G) :
    X j ^ b * F.val = X i ^ a * G.val := by
  let W := Proj.basicOpen (attachingGrading R) ((X i : MvPolynomial (AttachingLabels) R) * X j)
  have hw : W ≤ baseOpen R i ⊓ baseOpen R j :=
    (Proj.basicOpen_mul (attachingGrading R) (X i) (X j)).le
  have hI := HomogeneousIdeal.mem_irrelevant_of_mem (attachingGrading R) two_pos
    (SetLike.mul_mem_graded (baseCoord_degree R i) (baseCoord_degree R j))
  have e : (Proj.twistingSheaf (attachingGrading R) D).presheaf.map (homOfLE (hw.trans inf_le_left)).op
      (actualRestriction R s i) =
    (Proj.twistingSheaf (attachingGrading R) D).presheaf.map (homOfLE (hw.trans inf_le_right)).op
      (actualRestriction R s j) := Proj.twistingSheaf.ext fun _ ↦ rfl
  rw [hF, hG, actualFraction, actualFraction, Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.res_const, Proj.twistingSheaf.const_eq_const_iff hI] at e
  obtain ⟨q, hq⟩ := e
  exact sub_eq_zero.mp ((((MvPolynomial.isRegular_X (n := i) (R := R)).mul
    (MvPolynomial.isRegular_X (n := j) (R := R))).pow q).left.mul_left_eq_zero_iff.mp hq)

end
end BiranII.NativeAttachingBinaryProjectiveFractions
