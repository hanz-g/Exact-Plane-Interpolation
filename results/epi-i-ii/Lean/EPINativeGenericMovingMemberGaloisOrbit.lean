import EPINativeGenericMovingMemberGaloisDescent
import EPINativeGenericMovingMemberNormalization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas

/-! The actual irreducible generic polynomial has a single orbit of
normalized irreducible factors over every finite Galois extension. The
product includes every distinct conjugate only once. Descent of this
literal invariant product forces the complementary factor to be a
unit; no transitivity or squarefreeness assumption is used. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial Function
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}

private theorem map_conj_trans (g h : E ≃ₐ[F] E) (w : MvPolynomial (Fin n) E) :
    MvPolynomial.map g.toAlgHom.toRingHom (MvPolynomial.map h.toAlgHom.toRingHom w) =
      MvPolynomial.map (h.trans g).toAlgHom.toRingHom w := by
  apply MvPolynomial.ext
  intro d
  exact (coeff_map g.toAlgHom.toRingHom _ d).trans
    ((congrArg g.toAlgHom (coeff_map h.toAlgHom.toRingHom w d)).trans
      (coeff_map (h.trans g).toAlgHom.toRingHom w d).symm)

private theorem map_conj_inverse (g : E ≃ₐ[F] E) (w : MvPolynomial (Fin n) E) :
    MvPolynomial.map g.symm.toAlgHom.toRingHom (MvPolynomial.map g.toAlgHom.toRingHom w) = w := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_map]
  exact g.symm_apply_apply (w.coeff d)

variable [FiniteDimensional F E] [IsGalois F E]

/-- A normalized finite orbit gives the actual entire polynomial
factorization up to a unit. Every normalized irreducible divisor
belongs to this very orbit, not to some newly chosen set. -/
theorem actual_galois_normalized_factor_orbit
    (p : MvPolynomial (Fin n) F) (hp : Irreducible p)
    (u : MvPolynomial (Fin n) E) (hu : Irreducible u)
    (hud : u ∣ MvPolynomial.map (algebraMap F E) p) :
    ∃ S : Finset (MvPolynomial (Fin n) E),
      S.Nonempty ∧
      (∀ q, q ∈ S ↔ ∃ g : E ≃ₐ[F] E,
        MvPolynomial.map g.toAlgHom.toRingHom (coefficientNormalize u) = q) ∧
      (∀ q ∈ S, Irreducible q ∧ coefficientNormalize q = q) ∧
      Associated (MvPolynomial.map (algebraMap F E) p) (∏ q ∈ S, q) ∧
      (∀ q : MvPolynomial (Fin n) E, Irreducible q →
        q ∣ MvPolynomial.map (algebraMap F E) p →
        coefficientNormalize q ∈ S) := by
  classical
  let w := coefficientNormalize u
  have hwA : Associated u w := associated_coefficientNormalize u hu.ne_zero
  have hwI : Irreducible w := hwA.irreducible hu
  have hwN : coefficientNormalize w = w := coefficientNormalize_idempotent u hu.ne_zero
  have hwD : w ∣ MvPolynomial.map (algebraMap F E) p := hwA.symm.dvd.trans hud
  let S : Finset (MvPolynomial (Fin n) E) :=
    Finset.univ.image (fun g : E ≃ₐ[F] E => MvPolynomial.map g.toAlgHom.toRingHom w)
  have hmem (q : MvPolynomial (Fin n) E) : q ∈ S ↔ ∃ g : E ≃ₐ[F] E,
      MvPolynomial.map g.toAlgHom.toRingHom w = q := by
    simp [S]
  have hwMem : w ∈ S := (hmem w).mpr ⟨AlgEquiv.refl, by
    apply MvPolynomial.ext
    intro d
    exact coeff_map (AlgEquiv.refl : E ≃ₐ[F] E).toAlgHom.toRingHom w d⟩
  have hFac (q : MvPolynomial (Fin n) E) (hq : q ∈ S) :
      Irreducible q ∧ coefficientNormalize q = q ∧
        q ∣ MvPolynomial.map (algebraMap F E) p := by
    obtain ⟨g,rfl⟩ := (hmem q).mp hq
    refine ⟨?_,?_,?_⟩
    · exact (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin n) g.toRingEquiv)).mpr hwI
    · exact (coefficientNormalize_map g.toRingEquiv w).trans
        (congrArg (MvPolynomial.map g.toAlgHom.toRingHom) hwN)
    · have h := map_dvd (MvPolynomial.map g.toAlgHom.toRingHom) hwD
      rw [base_polynomial_fixed p g] at h
      exact h
  have hpair : (S : Set (MvPolynomial (Fin n) E)).Pairwise (IsRelPrime on id) := by
    intro a ha b hb hab
    refine (hFac a ha).1.isRelPrime_iff_not_dvd.mpr ?_
    intro h
    exact hab (eq_of_normalized_associated a b (hFac a ha).2.1 (hFac b hb).2.1
      ((hFac a ha).1.associated_of_dvd (hFac b hb).1 h))
  have hdvd : (∏ q ∈ S, q) ∣ MvPolynomial.map (algebraMap F E) p :=
    Finset.prod_dvd_of_isRelPrime (s := id) hpair (fun q hq => (hFac q hq).2.2)
  have hForward (g : E ≃ₐ[F] E) (q : MvPolynomial (Fin n) E) (hq : q ∈ S) :
      MvPolynomial.map g.toAlgHom.toRingHom q ∈ S := by
    obtain ⟨h,rfl⟩ := (hmem q).mp hq
    exact (hmem _).mpr ⟨h.trans g,(map_conj_trans g h w).symm⟩
  have hFixed (g : E ≃ₐ[F] E) :
      MvPolynomial.map g.toAlgHom.toRingHom (∏ q ∈ S, q) = ∏ q ∈ S, q := by
    rw [map_prod]
    refine Finset.prod_bijective (MvPolynomial.map g.toAlgHom.toRingHom)
      (MvPolynomial.mapEquiv (Fin n) g.toRingEquiv).bijective ?_ (fun _ _ => rfl)
    intro q
    constructor
    · exact hForward g q
    · intro hq
      have hh := hForward g.symm _ hq
      rwa [map_conj_inverse g q] at hh
  obtain ⟨v,hv⟩ := hdvd
  have hNonunit : ¬ IsUnit (∏ q ∈ S, q) :=
    fun h => hwI.not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem id hwMem) h)
  have hvUnit : IsUnit v :=
    (fixed_divisor_of_irreducible_trivial p hp _ v hv hFixed).resolve_left hNonunit
  have hAssoc : Associated (MvPolynomial.map (algebraMap F E) p) (∏ q ∈ S, q) := by
    rw [hv]
    exact associated_mul_unit_left _ _ hvUnit
  refine ⟨S,⟨w,hwMem⟩,hmem,fun q hq => ⟨(hFac q hq).1,(hFac q hq).2.1⟩,hAssoc,?_⟩
  intro q hq hqd
  have hd : q ∣ ∏ z ∈ S, id z := hqd.trans hAssoc.dvd
  obtain ⟨z,hz,hqz⟩ := hq.prime.exists_mem_finset_dvd hd
  have he : coefficientNormalize q = coefficientNormalize z :=
    coefficientNormalize_eq_of_associated q z (hq.associated_of_dvd (hFac z hz).1 hqz)
  rw [he,(hFac z hz).2.1]
  exact hz

end
end EPI.NativeGenericMovingMember
