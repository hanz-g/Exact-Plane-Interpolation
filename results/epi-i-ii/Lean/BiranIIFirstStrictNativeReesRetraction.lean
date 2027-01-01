import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.RingTheory.Polynomial.Ideal

/-! Graded nonflat specialization on the first absolute affine center.
The arrow is coefficientwise `τ ↦ 0` in the original Rees polynomials;
its splitting and degree-one labels do not assert any flat base change. -/
namespace BiranII.FirstStrictNativeReesRetraction
open Polynomial reesAlgebra
set_option autoImplicit false
noncomputable section

universe u

variable {A B : Type u} [CommRing A] [CommRing B]

private def coefficientReesMap (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map f ≤ J) : reesAlgebra I →+* reesAlgebra J := by
  let g : reesAlgebra I →+* Polynomial B := (Polynomial.mapRingHom f).comp (reesAlgebra I).val.toRingHom
  refine g.codRestrict (reesAlgebra J).toSubring ?_
  intro a
  change Polynomial.map f a.val ∈ reesAlgebra J
  apply (mem_reesAlgebra_iff _ _).mpr
  intro n
  rw [Polynomial.coeff_map]
  have hh : (I ^ n).map f ≤ J ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono h n
  exact hh (Ideal.mem_map_of_mem f ((mem_reesAlgebra_iff _ _).mp a.property n))

private theorem coefficientReesMap_apply (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map f ≤ J) (a : reesAlgebra I) :
    (coefficientReesMap f h a).val = Polynomial.map f a.val := rfl

private def coefficientReesGraded (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map f ≤ J) : grade I →+*ᵍ grade J where
  toRingHom := coefficientReesMap f h
  map_mem := by
    intro n a ha
    obtain ⟨d, hd, ha⟩ := reesAlgebra.mem_grade_iff.mp ha
    have hh : (I ^ n).map f ≤ J ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono h n
    refine reesAlgebra.mem_grade_iff.mpr ⟨f d, hh (Ideal.mem_map_of_mem f hd), ?_⟩
    rw [coefficientReesMap_apply, ← ha, Polynomial.map_monomial]

def originalFirstStrictPolynomialCentre (m : Ideal A) : Ideal (Polynomial A) :=
  m.map (Polynomial.C : A →+* Polynomial A) ⊔
    Ideal.span ({(Polynomial.X : Polynomial A)} : Set (Polynomial A))

private theorem constant_comp_C :
    (Polynomial.constantCoeff : Polynomial A →+* A).comp Polynomial.C = RingHom.id A := by
  apply RingHom.ext
  intro a
  change (Polynomial.C a).coeff 0 = a
  exact Polynomial.coeff_C_zero

theorem original_first_strict_polynomial_centre_map (m : Ideal A) :
    (originalFirstStrictPolynomialCentre m).map Polynomial.constantCoeff = m := by
  unfold originalFirstStrictPolynomialCentre
  rw [Ideal.map_sup, Ideal.map_map, constant_comp_C, Ideal.map_id, Ideal.map_span,
    Set.image_singleton]
  simp [Polynomial.constantCoeff_apply]

def originalFirstStrictReesSpecialize (m : Ideal A) :
    grade (originalFirstStrictPolynomialCentre m) →+*ᵍ grade m := by
  let c : Polynomial A →+* A := Polynomial.constantCoeff
  have hc : (originalFirstStrictPolynomialCentre m).map c ≤ m :=
    (original_first_strict_polynomial_centre_map m).le
  exact coefficientReesGraded (A := Polynomial A) (B := A)
    (I := originalFirstStrictPolynomialCentre m) (J := m) c hc

def originalFirstStrictReesSection (m : Ideal A) :
    grade m →+*ᵍ grade (originalFirstStrictPolynomialCentre m) := by
  let c : A →+* Polynomial A := Polynomial.C
  have hc : m.map c ≤ originalFirstStrictPolynomialCentre m := le_sup_left
  exact coefficientReesGraded (A := A) (B := Polynomial A)
    (I := m) (J := originalFirstStrictPolynomialCentre m) c hc

theorem original_first_strict_rees_specialize_readback (m : Ideal A)
    (a : reesAlgebra (originalFirstStrictPolynomialCentre m)) :
    (originalFirstStrictReesSpecialize m a).val = Polynomial.map Polynomial.constantCoeff a.val := rfl

theorem original_first_strict_rees_specialize_section (m : Ideal A) (a : reesAlgebra m) :
    originalFirstStrictReesSpecialize m (originalFirstStrictReesSection m a) = a := by
  apply Subtype.ext
  change Polynomial.map Polynomial.constantCoeff (Polynomial.map Polynomial.C a.val) = a.val
  rw [Polynomial.map_map, constant_comp_C, Polynomial.map_id]

theorem original_first_strict_rees_specialize_monomial (m : Ideal A) {n : ℕ}
    {p : Polynomial A} (hp : p ∈ originalFirstStrictPolynomialCentre m ^ n) :
    (originalFirstStrictReesSpecialize m
      (⟨Polynomial.monomial n p, reesAlgebra.monomial_mem.mpr hp⟩ :
        reesAlgebra (originalFirstStrictPolynomialCentre m))).val =
      Polynomial.monomial n (p.coeff 0) := by
  exact (original_first_strict_rees_specialize_readback m
    (⟨Polynomial.monomial n p, reesAlgebra.monomial_mem.mpr hp⟩ :
      reesAlgebra (originalFirstStrictPolynomialCentre m))).trans
    (Polynomial.map_monomial (Polynomial.constantCoeff : Polynomial A →+* A))

end
end BiranII.FirstStrictNativeReesRetraction
