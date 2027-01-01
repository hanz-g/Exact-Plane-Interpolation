import EPIPaperICriticalActualMarkedCutSecondOrder

/-! Low Hasse coefficients of the same integral polynomial and the
same ordered marks descend from any specified injective map from the
original DVR to a field. The full-DVR vanishing is established first,
then reduced to the literal quotient by the square of the original t. -/
namespace EPIPaperI.CriticalSameDVRHasseDescent
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalActualMarkedCutSecondOrder

noncomputable section
set_option autoImplicit false

universe u v w
variable {A : Type w} [CommRing A] {K : Type v} [Field K]

theorem map_literal_markCoordinate (e : A →+* K) (q : A × A) (i : Fin 2) :
    e (markCoordinate q i) = markCoordinate (e q.1, e q.2) i := by
  fin_cases i
  · rfl
  · rfl

theorem map_shiftToMarkedOrigin_eq_field_shift (e : A →+* K) (q : A × A)
    (F : MvPolynomial (Fin 2) A) :
    MvPolynomial.map e (shiftToMarkedOrigin (markCoordinate q) F) =
      shift (e q.1, e q.2) (MvPolynomial.map e F) := by
  have h :
      (MvPolynomial.map e).comp (shiftToMarkedOrigin (markCoordinate q)) =
      (shift (e q.1, e q.2)).toRingHom.comp (MvPolynomial.map e) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.map e (shiftToMarkedOrigin (markCoordinate q) (C r)) =
        shift (e q.1, e q.2) (MvPolynomial.map e (C r))
      simp only [shiftToMarkedOrigin, eval₂Hom_C, MvPolynomial.map_C, shift_C]
    · intro i
      change MvPolynomial.map e (shiftToMarkedOrigin (markCoordinate q) (X i)) =
        shift (e q.1, e q.2) (MvPolynomial.map e (X i))
      simp only [shiftToMarkedOrigin, eval₂Hom_X', map_add, MvPolynomial.map_X,
        MvPolynomial.map_C, shift_X, map_literal_markCoordinate]
  exact RingHom.congr_fun h F

theorem integral_low_coefficients_of_field_marked_power
    (e : A →+* K) (he : Function.Injective e) (q : A × A) (m : ℕ)
    (F : MvPolynomial (Fin 2) A) (h : MvPolynomial.map e F ∈ markedIdeal (e q.1, e q.2) ^ m) :
    ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < m →
      (shiftToMarkedOrigin (markCoordinate q) F).coeff d = 0 := by
  intro d hd
  have hzero := (marked_iff (e q.1, e q.2) m (MvPolynomial.map e F)).mp h (d 0) (d 1) hd
  rw [index_eta] at hzero
  apply he
  rw [← MvPolynomial.coeff_map, map_shiftToMarkedOrigin_eq_field_shift, hzero, map_zero]

variable {k : Type u} [Field k]

theorem original_low_coefficients_mod_t_square_of_same_field_marked_power
    (e : Base k →+* K) (he : Function.Injective e) (p : Marks k) (n : Fin 10 → ℕ) (F : Plane k)
    (h : ∀ i : Fin 10,
      MvPolynomial.map e F ∈ markedIdeal (e (p i).1, e (p i).2) ^ n i) :
    ∀ (i : Fin 10) (d : Fin 2 →₀ ℕ), d 0 + d 1 < n i →
      (MvPolynomial.map (Ideal.Quotient.mk (baseSecondIdeal k))
        (shiftToMarkedOrigin (markCoordinate (p i)) F)).coeff d = 0 := by
  intro i d hd
  rw [MvPolynomial.coeff_map, integral_low_coefficients_of_field_marked_power
    e he (p i) (n i) F (h i) d hd, map_zero]

end
end EPIPaperI.CriticalSameDVRHasseDescent
