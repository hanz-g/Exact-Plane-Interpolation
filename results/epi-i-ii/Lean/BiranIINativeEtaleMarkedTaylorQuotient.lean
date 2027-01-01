import BiranIIUniversalEtaleTaylorRing
import BiranIIEtaleMarkedPowerWithoutGlobalImage
import EPI.PolynomialJet

/-! Normalize the actual marked thickening of an étale affine chart
over a field. The original point is the reduction r and the actual
scheme-theoretic thickening is (ker r)^n. The coordinate comparison
is the genuine marked-power equivalence, followed by the actual
polynomial translation, not an arbitrary isomorphism of vector spaces. -/
namespace BiranII.NativeEtaleMarkedTaylorQuotient
open MvPolynomial UniversalEtaleTaylorRing
open EPIOneMarkedRees EPI.PolynomialJet
open BiranII.EtaleMarkedPowerWithoutGlobalImage
set_option autoImplicit false
noncomputable section
universe u
variable {F B : Type u} [Field F] [CommRing B]

theorem shift_constantCoeff (p : F × F) :
    (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) F →+* F).comp
      (EPI.PolynomialJet.shift p).toRingHom = MvPolynomial.eval (markCoordinate p) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    change constantCoeff (EPI.PolynomialJet.shift p (C x)) = eval (markCoordinate p) (C x)
    rw [EPI.PolynomialJet.shift_C,constantCoeff_C,eval_C]
  · intro i
    change constantCoeff (EPI.PolynomialJet.shift p (X i)) = eval (markCoordinate p) (X i)
    rw [EPI.PolynomialJet.shift_X,map_add,constantCoeff_X,constantCoeff_C,eval_X,zero_add]

theorem shifted_marked_power (p : F × F) (n : ℕ) :
    ((RingHom.ker (MvPolynomial.eval (markCoordinate p)))^n).map
        (EPI.PolynomialJet.shift p).toRingHom = (EpsIdeal F)^n := by
  have hker : RingHom.ker (MvPolynomial.eval (markCoordinate p)) =
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) F →+* F)).comap
        (EPI.PolynomialJet.shift p).toRingHom := by
    rw [← shift_constantCoeff p]
    rfl
  have hshift : Function.Surjective (EPI.PolynomialJet.shift p).toRingHom :=
    (EPI.PolynomialJet.shift p).toRingEquiv.surjective
  rw [Ideal.map_pow,hker,Ideal.map_comap_of_surjective _ hshift,ker_constantCoeff F]

theorem actual_etale_marked_taylor_normalization
    (φ : MvPolynomial (Fin 2) F →+* B) (hφ : φ.Etale)
    (r : B →+* F) (p : F × F)
    (hp : r.comp φ = MvPolynomial.eval (markCoordinate p))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ e : (B ⧸ (RingHom.ker r)^n) ≃+* Truncated F n,
      (∀ x : MvPolynomial (Fin 2) F,
        e (Ideal.Quotient.mk _ (φ x)) =
          Ideal.Quotient.mk _ (EPI.PolynomialJet.shift p x)) ∧
      (∀ b : B, augmentation F n hn (e (Ideal.Quotient.mk _ b)) = r b) := by
  let q := MvPolynomial.eval (markCoordinate p)
  have hq : Function.Surjective q := fun a => ⟨MvPolynomial.C a, MvPolynomial.eval_C (f := markCoordinate p) a⟩
  obtain ⟨e₀,he₀⟩ := actual_etale_marked_power_without_global_image φ hφ q r hq hp n hn
  let e₁ : (MvPolynomial (Fin 2) F ⧸ (RingHom.ker q)^n) ≃+* Truncated F n :=
    Ideal.quotientEquiv _ _ (EPI.PolynomialJet.shift p).toRingEquiv
      (shifted_marked_power p n).symm
  let e := e₀.symm.trans e₁
  have he (x : MvPolynomial (Fin 2) F) :
      e (Ideal.Quotient.mk _ (φ x)) =
        Ideal.Quotient.mk _ (EPI.PolynomialJet.shift p x) := by
    change e₁ (e₀.symm (Ideal.Quotient.mk _ (φ x))) = _
    rw [←he₀ x,RingEquiv.symm_apply_apply]
    rfl
  refine ⟨e,he,?_⟩
  intro b
  obtain ⟨z,hz⟩ := e₀.surjective (Ideal.Quotient.mk ((RingHom.ker r)^n) b)
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hxb : Ideal.Quotient.mk ((RingHom.ker r)^n) (φ x) =
      Ideal.Quotient.mk ((RingHom.ker r)^n) b := (he₀ x).symm.trans hz
  let d : (B ⧸ (RingHom.ker r)^n) →+* F :=
    Ideal.Quotient.lift _ r (Ideal.pow_le_self hn)
  have hd : r (φ x) = r b := congrArg d hxb
  calc
    _ = augmentation F n hn (e (Ideal.Quotient.mk _ (φ x))) :=
      congrArg (fun z => augmentation F n hn (e z)) hxb.symm
    _ = augmentation F n hn (Ideal.Quotient.mk _ (EPI.PolynomialJet.shift p x)) := by rw [he x]
    _ = q x := by
      rw [augmentation_mk]
      exact RingHom.congr_fun (shift_constantCoeff p) x
    _ = r (φ x) := (RingHom.congr_fun hp x).symm
    _ = r b := hd

theorem normalized_taylor_detects_kernel
    (r : B →+* F) (n : ℕ)
    (e : (B ⧸ (RingHom.ker r)^n) ≃+* Truncated F n)
    (b : B) :
    e (Ideal.Quotient.mk _ b) = 0 ↔ b ∈ (RingHom.ker r)^n := by
  rw [← map_zero e]
  exact e.injective.eq_iff.trans Ideal.Quotient.eq_zero_iff_mem
end
end BiranII.NativeEtaleMarkedTaylorQuotient
