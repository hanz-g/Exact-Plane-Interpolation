import EPICobleActualNativeReesPolynomialReverse

/-! Two-sided inverse of the already checked genuine native Rees chart
readback. The other composite is fixed by the affine blowup universal
property over the original K[x,y], using the checked fraction readback
rather than unfolding the localization algebra or inferring the right inverse. -/
noncomputable section
namespace EPIOneMarkedRees.NativePolynomial

open EPIOneMarkedRees.Overlap EPIOneMarkedRees.Overlap.Fractions
open EPIOneMarkedRees.IdealSections.Principal

universe u
variable {K : Type u} [Field K]

private theorem ringHom_eq_id_of_fraction_clearing
    {A B L : Type*} [CommRing A] [CommRing B] [Field L]
    (φ : A →+* B) (f : B →+* L) (β : A →+* L) (a : A) (F : B →+* B)
    (hinj : Function.Injective f) (hβ : ∀ x : A, f (φ x) = β x)
    (ha : β a ≠ 0) (hF : F.comp φ = φ)
    (hclear : ∀ z : B, ∃ n : ℕ, ∃ x : A, f z * β a ^ n = β x) :
    F = RingHom.id B := by
  apply RingHom.ext
  intro z
  obtain ⟨n, x, hz⟩ := hclear z
  have hread (w : B) : f (w * φ a ^ n) = f w * β a ^ n :=
    (map_mul f w (φ a ^ n)).trans
      (congrArg (fun q : L => f w * q)
        ((map_pow f (φ a) n).trans (congrArg (fun q : L => q ^ n) (hβ a))))
  have hzB : z * φ a ^ n = φ x :=
    hinj ((hread z).trans (hz.trans (hβ x).symm))
  have hfix (b : A) : F (φ b) = φ b := RingHom.congr_fun hF b
  have hzF : F z * φ a ^ n = φ x := by
    calc
      F z * φ a ^ n = F (z * φ a ^ n) := by rw [map_mul, map_pow, hfix a]
      _ = F (φ x) := congrArg F hzB
      _ = φ x := hfix x
  have hcancel : f (F z) * β a ^ n = f z * β a ^ n :=
    (hread (F z)).symm.trans ((congrArg f hzF).trans ((hβ x).trans hz.symm))
  exact hinj (mul_right_cancel₀ (pow_ne_zero n ha) hcancel)

private theorem nativeChart_RingHom_eq_id (p : K × K) (i : Fin 2)
    (F : NativeChart p i →+* NativeChart p i)
    (hF : F.comp (nativeCoeff p i) = nativeCoeff p i) :
    F = RingHom.id (NativeChart p i) := by
  have hnonzero : baseCoeff K (markedGenerator p i) ≠ 0 := by
    intro h
    exact (markedGenerator_prime p i).ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
  exact ringHom_eq_id_of_fraction_clearing
    (A := R K) (B := NativeChart p i) (L := BaseFrac K)
    (nativeCoeff p i) (chartFrac p i) (baseCoeff K) (markedGenerator p i) F
    (chartFrac_injective p i) (chartFrac_nativeCoeff p i) hnonzero hF
    (chartFrac_exists_cleared p i)

theorem polynomialToChart_comp_forward (p : K × K) (i : Fin 2) :
    (polynomialToChart p i).comp (chartToPolynomial p i) = RingHom.id (NativeChart p i) :=
  nativeChart_RingHom_eq_id p i ((polynomialToChart p i).comp (chartToPolynomial p i))
    (polynomialToChart_forward_comp_coeff p i)

def nativePolynomialEquiv (p : K × K) (i : Fin 2) : NativeChart p i ≃+* R K where
  toFun := chartToPolynomial p i
  invFun := polynomialToChart p i
  left_inv := RingHom.congr_fun (polynomialToChart_comp_forward p i)
  right_inv := RingHom.congr_fun (chartToPolynomial_comp_reverse p i)
  map_mul' := map_mul (chartToPolynomial p i)
  map_add' := map_add (chartToPolynomial p i)

theorem nativePolynomialEquiv_radius (p : K × K) (i : Fin 2) :
    nativePolynomialEquiv p i (nativeCoeff p i (markedGenerator p i)) =
      MvPolynomial.X (0 : Fin 2) :=
  (chartToPolynomial_marked p i i).trans (ite_eq_left rfl)

theorem nativePolynomialEquiv_ratio (p : K × K) (i : Fin 2) :
    nativePolynomialEquiv p i (chartRatio p i) = MvPolynomial.X (1 : Fin 2) :=
  chartToPolynomial_ratio p i

end EPIOneMarkedRees.NativePolynomial
