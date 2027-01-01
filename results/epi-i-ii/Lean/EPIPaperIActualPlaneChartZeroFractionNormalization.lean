import EPIPaperIActualPlaneChartZeroHomogeneousFraction

/-! The real denominator comparison in the original X₀ localization.
This is not the two-sided inverse of dehomogenization. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartZero.FractionNormalization

open EPIPaperI.ActualPlaneChartZero.Fractions

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev x₀ : Poly₃ K := MvPolynomial.X (0 : Fin 3)
abbrev locRing := Localization.Away (x₀ K)

private theorem x₀_mem : x₀ K ∈ grade K (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K 0)

private theorem clear_mk (d : ℕ) (F : Poly₃ K)
    (hF : F ∈ grade K (d • (1 : ℕ))) :
    (Away.mk (grade K) (x₀_mem K) d F hF).val *
      (algebraMap (Poly₃ K) (locRing K) (x₀ K)) ^ d =
      algebraMap (Poly₃ K) (locRing K) F := by
  let s : Submonoid.powers (x₀ K) := ⟨x₀ K ^ d, ⟨d, rfl⟩⟩
  have hValue : (Away.mk (grade K) (x₀_mem K) d F hF).val =
      IsLocalization.mk' (locRing K) F s :=
    (Away.val_mk (grade K) d (x₀_mem K) F hF).trans
      (Localization.mk_eq_mk'_apply F s)
  have hPower : algebraMap (Poly₃ K) (locRing K) (s : Poly₃ K) =
      (algebraMap (Poly₃ K) (locRing K) (x₀ K)) ^ d :=
    map_pow (algebraMap (Poly₃ K) (locRing K)) (x₀ K) d
  exact (congrArg₂ (fun a b : locRing K => a * b) hValue hPower.symm).trans
    (IsLocalization.mk'_spec (locRing K) F s)

/-- Every genuine chart element admits a numerator homogeneous of the same
actual degree as the corresponding X₀ power. -/
theorem every_chart_element_is_homogeneousFraction (z : chartRing K) :
    ∃ (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d), homogeneousFraction K d F hF = z := by
  obtain ⟨d, F, hF, h⟩ := Away.mk_surjective (grade K) (x₀_mem K) z
  have h' : F ∈ grade K d := by
    simpa only [Nat.nsmul_eq_mul, mul_one] using hF
  exact ⟨d, F, h', h⟩

theorem homogeneousFraction_clear_X₀ (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    (homogeneousFraction K d F hF).val *
      (algebraMap (Poly₃ K) (locRing K) (x₀ K)) ^ d =
      algebraMap (Poly₃ K) (locRing K) F := by
  have hn : F ∈ grade K (d • (1 : ℕ)) := by
    simpa only [Nat.nsmul_eq_mul, mul_one] using hF
  exact clear_mk K d F hn

theorem coordinateRatio_clear_X₀ (i : Fin 2) :
    (coordinateRatio K i).val * (algebraMap (Poly₃ K) (locRing K) (x₀ K)) =
      algebraMap (Poly₃ K) (locRing K) (MvPolynomial.X i.succ) := by
  have hg : (MvPolynomial.X i.succ : Poly₃ K) ∈ grade K (1 : ℕ) :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K i.succ)
  have hn : (MvPolynomial.X i.succ : Poly₃ K) ∈ grade K (1 • (1 : ℕ)) := by
    simpa only [one_nsmul] using hg
  have h : (coordinateRatio K i).val *
      (algebraMap (Poly₃ K) (locRing K) (x₀ K)) ^ (1 : ℕ) =
      algebraMap (Poly₃ K) (locRing K) (MvPolynomial.X i.succ) :=
    clear_mk K 1 (MvPolynomial.X i.succ) hn
  rw [pow_one] at h
  exact h

end
end EPIPaperI.ActualPlaneChartZero.FractionNormalization
