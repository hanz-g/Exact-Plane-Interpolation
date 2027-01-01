import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The common principal shrinking for a supplied ordered roster q on the
original parameter ring. Divisibility keeps a witness for every ordered pair.
The result does not produce a geometric roster or a second blowup. -/
namespace BiranII.OriginalTauOrderedMarkedShrinking

open scoped BigOperators
set_option autoImplicit false

noncomputable section
universe u v w
variable {R : Type u} [CommRing R] {K : Type v} [Field K]
variable {ι : Type w} [Fintype ι] (q : ι → Fin 2 → R) (ρ : R →+* K)

theorem residue_distinct_roster_common_denominator
    (h : Pairwise fun i j => ∃ a : Fin 2, ρ (q i a) ≠ ρ (q j a)) :
    ∃ D : R, ρ D ≠ 0 ∧
      Pairwise (fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) := by
  classical
  let c (p : ι × ι) (hp : p.1 ≠ p.2) : Fin 2 := Classical.choose (h hp)
  let δ (p : ι × ι) : R :=
    if hp : p.1 ≠ p.2 then q p.1 (c p hp) - q p.2 (c p hp) else 1
  let D := ∏ p : ι × ι, δ p
  have hOn (p : ι × ι) (hp : p.1 ≠ p.2) :
      δ p = q p.1 (c p hp) - q p.2 (c p hp) := dite_eq_left hp
  have hOff (p : ι × ι) (hp : ¬ p.1 ≠ p.2) : δ p = 1 := dite_eq_right hp
  have hn (p : ι × ι) : ρ (δ p) ≠ 0 := by
    by_cases hp : p.1 ≠ p.2
    · rw [hOn p hp, map_sub]
      exact sub_ne_zero.mpr (Classical.choose_spec (h hp))
    · rw [hOff p hp, map_one]
      exact one_ne_zero
  refine ⟨D, ?_, ?_⟩
  · change ρ (∏ p : ι × ι, δ p) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun p _ => hn p)
  · intro i j hij
    let p : ι × ι := (i,j)
    have hp : p.1 ≠ p.2 := hij
    refine ⟨c p hp, ?_⟩
    change (q p.1 (c p hp) - q p.2 (c p hp)) ∣ D
    rw [← hOn p hp]
    exact Finset.dvd_prod_of_mem δ (Finset.mem_univ p)

theorem residue_distinct_roster_common_principal_shrink
    (h : Pairwise fun i j => ∃ a : Fin 2, ρ (q i a) ≠ ρ (q j a)) :
    ∃ D : R, ρ D ≠ 0 ∧
      (∃ ρD : Localization.Away D →+* K,
        ρD.comp (algebraMap R (Localization.Away D)) = ρ) ∧
      Pairwise (fun i j => ∃ a : Fin 2,
        IsUnit (algebraMap R (Localization.Away D) (q i a - q j a))) := by
  obtain ⟨D, hD, hdiv⟩ := residue_distinct_roster_common_denominator q ρ h
  have hu : IsUnit (ρ D) := isUnit_iff_ne_zero.mpr hD
  refine ⟨D, hD, ⟨IsLocalization.Away.lift D hu, IsLocalization.Away.lift_comp D hu⟩, ?_⟩
  intro i j hij
  obtain ⟨a, ha⟩ := hdiv hij
  exact ⟨a, IsLocalization.Away.isUnit_of_dvd (S := Localization.Away D) D ha⟩

end
end BiranII.OriginalTauOrderedMarkedShrinking
