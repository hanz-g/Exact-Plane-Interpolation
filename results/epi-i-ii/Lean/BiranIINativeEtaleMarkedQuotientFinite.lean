import BiranIINativeTruncatedTaylorExactColumn
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Exact native marked etale quotient length, preserving the same
finite theorem FQNs from the earlier unrun source and reusing the
stronger literal truncated Taylor coefficient isomorphism. -/
namespace BiranII.NativeEtaleMarkedQuotientFinite
open MvPolynomial BiranII.UniversalEtaleTaylorRing
open BiranII.NativeEtaleMarkedTaylorQuotient BiranII.NativeEtaleMarkedTaylorScalarExtension
open EPIOneMarkedRees EPI.PolynomialJet BiranII.NativeTruncatedTaylorExactColumn
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_truncated_taylor_finite (k : Type u) [Field k] (n : ℕ) :
    FiniteDimensional k (Truncated k n) :=
  (native_truncated_Taylor_exact_length k n).1

theorem actual_native_etale_marked_quotient_exact_length
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale)
    (r : A →ₐ[k] k) (p : k × k)
    (hp : r.toRingHom.comp φ.toRingHom = MvPolynomial.eval (markCoordinate p))
    (n : ℕ) : FiniteDimensional k (A ⧸ (RingHom.ker r.toRingHom)^n) ∧
      Module.finrank k (A ⧸ (RingHom.ker r.toRingHom)^n) = BiranII.tri n := by
  by_cases hn : n = 0
  · subst n
    rw [pow_zero,Ideal.one_eq_top]
    let _ : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    refine ⟨FiniteDimensional.of_injective (0 : (A ⧸ (⊤ : Ideal A)) →ₗ[k] k)
      (fun a b _ => Subsingleton.elim a b),?_⟩
    rw [Module.finrank_zero_of_subsingleton]; rfl
  · obtain ⟨e,he,_hred⟩ := actual_etale_marked_taylor_normalization
      φ.toRingHom hφ r.toRingHom p hp n hn
    let Q := A ⧸ (RingHom.ker r.toRingHom)^n
    let E : Q ≃ₗ[k] Truncated k n := {
      toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := by
        intro a b
        change e (a • b) = a • e b
        have hC : φ (MvPolynomial.C a) = algebraMap k A a := by
          simpa only [MvPolynomial.algebraMap_eq] using φ.commutes a
        have h := he (MvPolynomial.C a)
        change e (Ideal.Quotient.mk _ (φ (MvPolynomial.C a))) =
          Ideal.Quotient.mk _ (EPI.PolynomialJet.shift p (MvPolynomial.C a)) at h
        rw [hC,EPI.PolynomialJet.shift_C] at h
        have heC : e (algebraMap k Q a) = algebraMap k (Truncated k n) a := h
        rw [Algebra.smul_def a b,Algebra.smul_def a (e b),map_mul,heC] }
    obtain ⟨hF,hLen⟩ := native_truncated_Taylor_exact_length k n
    let _ : Module.Finite k (Truncated k n) := hF
    exact ⟨Module.Finite.equiv E.symm,E.finrank_eq.trans hLen⟩


theorem actual_native_etale_marked_quotient_finite
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale)
    (r : A →ₐ[k] k) (p : k × k)
    (hp : r.toRingHom.comp φ.toRingHom = MvPolynomial.eval (markCoordinate p))
    (n : ℕ) : FiniteDimensional k (A ⧸ (RingHom.ker r.toRingHom)^n) :=
  (actual_native_etale_marked_quotient_exact_length k A φ hφ r p hp n).1
end
end BiranII.NativeEtaleMarkedQuotientFinite
