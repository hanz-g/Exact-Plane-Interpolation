import EPIPaperICriticalActualRelativeTenMarkCenter
import EPIPaperICriticalMarkedPolynomialForwardLift
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The same full-DVR shift used by the checked mod-t² forward lift,
before reducing anything. It carries the original pair of centered generators
to the two variables and identifies every original marked power with vanishing
of the corresponding Hasse coefficients. -/
namespace EPIPaperI.CriticalOriginalRelativeMarkedHassePower
open MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalMarkedPolynomialForwardLift

set_option autoImplicit false
noncomputable section
variable {k : Type*} [Field k]

private theorem shift_axis (p : Marks k) (i : Fin 10) (a : Fin 2) :
    shiftToMarkedOrigin (markCoordinate (p i)) (axis p i a) = X a := by
  rw [axis, map_sub]
  simp only [shiftToMarkedOrigin, eval₂Hom_X', eval₂Hom_C, add_sub_cancel_right]

private def actualMarkedShift (p : Marks k) (i : Fin 10) : Plane k ≃+* Plane k :=
  RingEquiv.ofRingHom
    (shiftToMarkedOrigin (markCoordinate (p i)))
    (eval₂Hom C (axis p i))
    (by
      apply MvPolynomial.ringHom_ext
      · intro c
        change shiftToMarkedOrigin (markCoordinate (p i)) (eval₂Hom C (axis p i) (C c)) = C c
        simp only [shiftToMarkedOrigin, eval₂Hom_C]
      · intro a
        change shiftToMarkedOrigin (markCoordinate (p i)) (eval₂Hom C (axis p i) (X a)) = X a
        rw [eval₂Hom_X', shift_axis])
    (by
      apply MvPolynomial.ringHom_ext
      · intro c
        change eval₂Hom C (axis p i) (shiftToMarkedOrigin (markCoordinate (p i)) (C c)) = C c
        simp only [shiftToMarkedOrigin, eval₂Hom_C]
      · intro a
        change eval₂Hom C (axis p i) (shiftToMarkedOrigin (markCoordinate (p i)) (X a)) = X a
        simp only [shiftToMarkedOrigin, eval₂Hom_X', map_add, eval₂Hom_C, axis, sub_add_cancel])

private theorem actual_mark_maps_to_variables (p : Marks k) (i : Fin 10) :
    (mark p i).map (actualMarkedShift p i).toRingHom =
      MvPolynomial.idealOfVars (Fin 2) (Base k) := by
  change (Ideal.span (Set.range (axis p i))).map (actualMarkedShift p i).toRingHom =
    Ideal.span (Set.range (X : Fin 2 → Plane k))
  rw [Ideal.map_span]
  congr 1
  ext F
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (shift_axis p i a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨axis p i a, ⟨a, rfl⟩, shift_axis p i a⟩

theorem original_mark_power_iff_same_shifted_hasse (p : Marks k) (i : Fin 10)
    (n : ℕ) (F : Plane k) :
    F ∈ (mark p i) ^ n ↔ ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n →
      (shiftToMarkedOrigin (markCoordinate (p i)) F).coeff d = 0 := by
  have hm := Ideal.apply_mem_of_equiv_iff (f := actualMarkedShift p i) (x := F)
    (I := (mark p i) ^ n)
  change (actualMarkedShift p i) F ∈
    ((mark p i) ^ n).map (actualMarkedShift p i).toRingHom ↔ F ∈ (mark p i) ^ n at hm
  have hpow : ((mark p i) ^ n).map (actualMarkedShift p i).toRingHom =
      MvPolynomial.idealOfVars (Fin 2) (Base k) ^ n := by
    rw [Ideal.map_pow, actual_mark_maps_to_variables]
  rw [hpow] at hm
  change shiftToMarkedOrigin (markCoordinate (p i)) F ∈
    MvPolynomial.idealOfVars (Fin 2) (Base k) ^ n ↔ F ∈ (mark p i) ^ n at hm
  exact hm.symm.trans (by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two])

end
end EPIPaperI.CriticalOriginalRelativeMarkedHassePower
