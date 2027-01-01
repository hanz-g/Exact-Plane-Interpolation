import BiranIIAffineBaseChangeMaps
import BiranIIReesCoefficientActualAwayMap
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The actual induced map on degree-zero Rees localizations agrees with
the previously verified canonical universal-property map of affine rings. -/
namespace BiranII
open AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u

theorem reesAffineChart_clear (A : Type u) [CommRing A] (I : Ideal A)
    {a : A} (ha : a ∈ I) {n : ℕ} {x : reesAlgebra I}
    (hx : x ∈ ReesG I (n • (1 : ℕ))) :
    algebraMap A (affineChartRing I a) a ^ n *
      reesAlgebra.awayEquivAffineBlowup (Localization.Away a) ha
        (Away.mk (ReesG I) (reesAlgebra.monomialDegreeOne_mem_grade ha) n x hx) =
    algebraMap A (affineChartRing I a) (x.val.coeff n) := by
  apply Subtype.ext
  exact reesAlgebra.algebraMap_pow_mul_awayEquivAffineBlowup_mk
    (Localization.Away a) ha hx

variable {A : Type u} [CommRing A] [IsDomain A] (I : Ideal A) (a s : A)
  (ha : a ∈ I) (ha0 : a ≠ 0) (hs0 : s ≠ 0)

theorem reesCoefficientActualAwayMap_matchesAffineChange
    (z : Away (ReesG I) (reesAlgebra.monomialDegreeOne ha)) :
    reesAlgebra.awayEquivAffineBlowup
      (Localization.Away (algebraMap A (Localization.Away s) a))
      (Ideal.mem_map_of_mem (algebraMap A (Localization.Away s)) ha)
      (reesCoefficientActualAwayMap I (algebraMap A (Localization.Away s)) ha z) =
    affineChartChange_oldToTarget I a s ha ha0 hs0
      (reesAlgebra.awayEquivAffineBlowup (Localization.Away a) ha z) := by
  let S := Localization.Away s
  let f : A →+* S := algebraMap A S
  let J := I.map f
  let C := affineChartRing I a
  let D := affineChartChangeTarget I a s
  let o := affineChartChange_oldToTarget I a s ha ha0 hs0
  let b : D := algebraMap S D (f a)
  let := affineChartChange_target_domain I a s ha0 hs0
  have hb : b ≠ 0 := by
    intro hz
    exact ha0 (affineChartChange_target_coeff_injective I a s ha0 hs0
      (hz.trans (map_zero _).symm))
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective (ReesG I)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) z
  rw [reesCoefficientActualAwayMap_mk]
  apply mul_left_cancel₀ (pow_ne_zero n hb)
  have hOld := congrArg o (reesAffineChart_clear A I ha hx)
  have hNew := reesAffineChart_clear S J (Ideal.mem_map_of_mem f ha)
    (x := reesCoefficientGradedMap I f x) ((reesCoefficientGradedMap I f).map_mem hx)
  have hcoeff : (reesCoefficientGradedMap I f x).val.coeff n =
      f (x.val.coeff n) := by
    change (x.val.map f).coeff n = _
    rw [Polynomial.coeff_map]
  rw [hcoeff] at hNew
  have hc (r : A) : o (algebraMap A C r) = algebraMap S D (f r) :=
    (o.commutes r).trans (IsScalarTower.algebraMap_apply A S D r)
  let z : C := reesAlgebra.awayEquivAffineBlowup (Localization.Away a) ha
    (Away.mk (ReesG I) (reesAlgebra.monomialDegreeOne_mem_grade ha) n x hx)
  have hOldExplicit : o ((algebraMap A C a)^n * z) = o (algebraMap A C (x.val.coeff n)) := hOld
  have hOldAligned : b ^ n * o z = algebraMap S D (f (x.val.coeff n)) := by
    calc
      _ = o (algebraMap A C a)^n * o z :=
        congrArg (fun v : D => v^n * o z) (hc a).symm
      _ = o ((algebraMap A C a)^n * z) := by rw [map_mul, map_pow]
      _ = o (algebraMap A C (x.val.coeff n)) := hOldExplicit
      _ = _ := hc (x.val.coeff n)
  exact hNew.trans hOldAligned.symm

end
end BiranII
