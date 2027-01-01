import BiranIINativeEtaleMarkedTaylorQuotient
import BiranIIUniversalEtaleTaylorSpecialization

/-! The actual scalar-changed chart and its selected marked thickening
give exactly the specialized relative Taylor coefficient functions.
No choice of an unrelated polynomial basis at the moved point.
The maps a and φF are the true coefficient base-change maps. -/
namespace BiranII.NativeEtaleMarkedTaylorScalarExtension
open MvPolynomial UniversalEtaleTaylorRing UniversalEtaleTaylor
open UniversalEtaleTaylorSpecialization NativeEtaleMarkedTaylorQuotient
open EPIOneMarkedRees EPI.PolynomialJet
set_option autoImplicit false
noncomputable section
universe u
variable {k F A B : Type u} [Field k] [Field F] [CommRing A] [CommRing B]

theorem actual_scalar_extension_marked_taylor_coefficients
    (kF : k →+* F) (φ : MvPolynomial (Fin 2) k →+* A) (hφ : φ.Etale)
    (φF : MvPolynomial (Fin 2) F →+* B) (hφF : φF.Etale)
    (a : A →+* B) (hφa : a.comp φ = φF.comp (MvPolynomial.map kF))
    (r : B →+* F) (p : F × F)
    (hp : r.comp φF = MvPolynomial.eval (markCoordinate p))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ e : (B ⧸ (RingHom.ker r)^n) ≃+* Truncated F n,
      (∀ x : MvPolynomial (Fin 2) F,
        e (Ideal.Quotient.mk _ (φF x)) = Ideal.Quotient.mk _ (EPI.PolynomialJet.shift p x)) ∧
      ∀ (m : Fin 2 →₀ ℕ) (hm : m.degree < n) (f : A),
        truncatedCoeff F n m hm (e (Ideal.Quotient.mk _ (a f))) =
          (r.comp a) (truncatedCoeff A n m hm (universalEtaleTaylor φ hφ n hn f)) := by
  obtain ⟨e,he,hred⟩ := actual_etale_marked_taylor_normalization φF hφF r p hp n hn
  let T : B →+* Truncated F n := e.toRingHom.comp (Ideal.Quotient.mk _)
  let S : A →+* Truncated F n := T.comp a
  let q : A →+* F := r.comp a
  have hS : (augmentation F n hn).comp S = q := by
    apply RingHom.ext
    intro f
    exact hred (a f)
  have hC (c : k) : a (φ (MvPolynomial.C c)) = φF (MvPolynomial.C (kF c)) := by
    have h := RingHom.congr_fun hφa (MvPolynomial.C c)
    change a (φ (MvPolynomial.C c)) = φF ((MvPolynomial.map kF) (MvPolynomial.C c)) at h
    rw [MvPolynomial.map_C] at h
    exact h
  have hX (i : Fin 2) : a (φ (MvPolynomial.X i)) = φF (MvPolynomial.X i) := by
    have h := RingHom.congr_fun hφa (MvPolynomial.X i)
    change a (φ (MvPolynomial.X i)) = φF ((MvPolynomial.map kF) (MvPolynomial.X i)) at h
    rw [MvPolynomial.map_X] at h
    exact h
  have hqC (c : k) : q (φ (MvPolynomial.C c)) = kF c := by
    change r (a (φ (MvPolynomial.C c))) = _
    rw [hC]
    exact (RingHom.congr_fun hp (MvPolynomial.C (kF c))).trans (MvPolynomial.eval_C (f := markCoordinate p) (kF c))
  have hqX (i : Fin 2) : q (φ (MvPolynomial.X i)) = markCoordinate p i := by
    change r (a (φ (MvPolynomial.X i))) = _
    rw [hX]
    exact (RingHom.congr_fun hp (MvPolynomial.X i)).trans (MvPolynomial.eval_X (f := markCoordinate p) i)
  have hShift : S.comp φ = (truncatedMap q n).comp (shiftedCoordinateMap φ n) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change e (Ideal.Quotient.mk _ (a (φ (MvPolynomial.C c)))) =
        truncatedMap q n (shiftedCoordinateMap φ n (MvPolynomial.C c))
      rw [shiftedCoordinateMap,MvPolynomial.eval₂Hom_C]
      change e (Ideal.Quotient.mk _ (a (φ (MvPolynomial.C c)))) =
        truncatedMap q n (Ideal.Quotient.mk _ (MvPolynomial.C (φ (MvPolynomial.C c))))
      rw [hC,he,EPI.PolynomialJet.shift_C,truncatedMap_mk,MvPolynomial.map_C,hqC]
    · intro i
      change e (Ideal.Quotient.mk _ (a (φ (MvPolynomial.X i)))) =
        truncatedMap q n (shiftedCoordinateMap φ n (MvPolynomial.X i))
      rw [shiftedCoordinateMap,MvPolynomial.eval₂Hom_X']
      change e (Ideal.Quotient.mk _ (a (φ (MvPolynomial.X i)))) =
        truncatedMap q n (Ideal.Quotient.mk _
          (MvPolynomial.C (φ (MvPolynomial.X i)) + MvPolynomial.X i))
      rw [hX,he,EPI.PolynomialJet.shift_X,truncatedMap_mk,map_add (MvPolynomial.map q),
        MvPolynomial.map_C,MvPolynomial.map_X,hqX,
        add_comm (MvPolynomial.X i : MvPolynomial (Fin 2) F) (MvPolynomial.C (markCoordinate p i))]
  refine ⟨e,he,?_⟩
  intro m hm f
  exact actual_marked_taylor_coefficient φ hφ q n hn S hS hShift m hm f

theorem truncatedTaylor_coefficients_detect_zero (F : Type u) [Field F]
    (n : ℕ) (z : Truncated F n) :
    (∀ (m : Fin 2 →₀ ℕ) (hm : m.degree < n), truncatedCoeff F n m hm z = 0) ↔ z = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.eq_zero_iff_mem,mem_pow_idealOfVars_iff']
  constructor
  · intro h m hm
    exact h m hm
  · intro h m hm
    exact h m hm

theorem marked_quotient_taylor_vanishing
    (r : B →+* F) (n : ℕ) (e : (B ⧸ (RingHom.ker r)^n) ≃+* Truncated F n) (b : B) :
    (∀ (m : Fin 2 →₀ ℕ) (hm : m.degree < n),
        truncatedCoeff F n m hm (e (Ideal.Quotient.mk _ b)) = 0) ↔
      b ∈ (RingHom.ker r)^n :=
  (truncatedTaylor_coefficients_detect_zero F n _).trans (normalized_taylor_detects_kernel r n e b)
end
end BiranII.NativeEtaleMarkedTaylorScalarExtension
