import EPINativeGenericMovingMemberFiniteGaloisFactor
import EPINativeGenericMovingMemberGaloisOrbit

/-! An exact finite Galois orbit of actual polynomial factors remains
a family of distinct, nonassociated irreducible factors in the
algebraic closure. This retains the same finite field and conjugation
roster for the native boundary valuations; no new factorization or
Bertini premise is used. -/
namespace EPI.NativeGenericAbsoluteFactorOrbit
open MvPolynomial Finset
open EPI.NativeGenericMovingMember
set_option autoImplicit false
noncomputable section
universe u

/-- Normalization commutes with an injective field coefficient
map, not only with an automorphism of the same field. -/
theorem coefficientNormalize_field_map
    {E L : Type u} [Field E] [Field L] {n : ℕ}
    (a : E →+* L) (p : MvPolynomial (Fin n) E) :
    coefficientNormalize (MvPolynomial.map a p) =
      MvPolynomial.map a (coefficientNormalize p) := by
  have hs : (MvPolynomial.map a p).support = p.support :=
    support_map_of_injective p a.injective
  unfold coefficientNormalize
  rw [hs,coeff_map,map_mul,map_C]
  let c : E := p.coeff (supportAnchor p.support)
  have hi : a (c⁻¹) = (a c)⁻¹ := map_inv₀ a c
  exact congrArg (fun z : L => C z * MvPolynomial.map a p) hi.symm

theorem actual_generic_absolute_factor_orbit
    {F : Type u} [Field F] [CharZero F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (hp : Irreducible p) :
    ∃ E : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      ∃ (w : MvPolynomial (Fin n) E) (S : Finset (MvPolynomial (Fin n) E)),
        S.Nonempty ∧
        (∀ q, q ∈ S ↔ ∃ g : E ≃ₐ[F] E,
          MvPolynomial.map g.toAlgHom.toRingHom w = q) ∧
        (∀ q ∈ S, Irreducible q ∧ coefficientNormalize q = q ∧
          Irreducible (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q)) ∧
        (∀ q ∈ S, ∀ r ∈ S,
          Associated (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q)
            (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) r) → q = r) ∧
        Associated (MvPolynomial.map (algebraMap F E) p) (∏ q ∈ S, q) ∧
        Associated (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p)
          (∏ q ∈ S, MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q) := by
  classical
  obtain ⟨E,u,hAbs,hu,hud⟩ := actual_finite_galois_absolute_factor p hp
  let w := coefficientNormalize u
  have hWA : Associated u w := associated_coefficientNormalize u hu.ne_zero
  have hwAbs : Irreducible (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) w) :=
    (Associated.map (MvPolynomial.map (algebraMap E (AlgebraicClosure F))) hWA).irreducible hAbs
  obtain ⟨S,hS,hOrbit,hFac,hProd,_⟩ := actual_galois_normalized_factor_orbit p hp u hu hud
  have hAbsFac (q : MvPolynomial (Fin n) E) (hq : q ∈ S) :
      Irreducible (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q) := by
    obtain ⟨g,rfl⟩ := (hOrbit q).mp hq
    exact actual_absolute_irreducible_conjugate w hwAbs g
  have hNorm (q : MvPolynomial (Fin n) E) (hq : q ∈ S) :
      coefficientNormalize (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q) =
        MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q :=
    (coefficientNormalize_field_map (algebraMap E (AlgebraicClosure F)) q).trans
      (congrArg (MvPolynomial.map (algebraMap E (AlgebraicClosure F))) (hFac q hq).2)
  have hProdAbs :
      Associated (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p)
        (∏ q ∈ S, MvPolynomial.map (algebraMap E (AlgebraicClosure F)) q) := by
    have h :
        Associated (MvPolynomial.map (algebraMap E (AlgebraicClosure F))
          (MvPolynomial.map (algebraMap F E) p))
          (MvPolynomial.map (algebraMap E (AlgebraicClosure F)) (∏ q ∈ S, q)) :=
      Associated.map (MvPolynomial.map (algebraMap E (AlgebraicClosure F))) hProd
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq F E (AlgebraicClosure F),map_prod] at h
    exact h
  refine ⟨E,w,S,hS,hOrbit,?_,?_,hProd,hProdAbs⟩
  · intro q hq
    exact ⟨(hFac q hq).1,(hFac q hq).2,hAbsFac q hq⟩
  · intro q hq r hr hA
    exact (MvPolynomial.map_injective (algebraMap E (AlgebraicClosure F))
      (algebraMap E (AlgebraicClosure F)).injective)
        (eq_of_normalized_associated _ _ (hNorm q hq) (hNorm r hr) hA)

end
end EPI.NativeGenericAbsoluteFactorOrbit
