import BiranIISecondGraphNativeWeightedEqualizer
import BiranIISecondGraphNativeHomogeneousPivot
import BiranIISecondGraphWeightedOverlapClear
import BiranIIOriginalFirstNativeReesOverlapRatios

/-! Native graph chart equalizer for the actual homogeneous localizations.
The returned coefficient lies in the original graph ideal power, with no
change to the coefficient ring or to the two chosen pivot sections. -/
namespace BiranII.SecondGraphNativeWeightedAwayEqualizer
open Polynomial HomogeneousLocalization
open BiranII.SecondGraphNativeWeightedEqualizer BiranII.SecondGraphNativeHomogeneousPivot
open BiranII.SecondGraphWeightedOverlapFraction BiranII.SecondGraphWeightedOverlapClear
open BiranII.OriginalFirstNativeReesOverlapRatios
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def nativeWeightedAwayCoefficient (J : Ideal R) {a : R} (ha : a ∈ J) (n : ℕ) (s : ↥(J ^ n)) :
    Away (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne ha) :=
  Away.mk (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne_mem_grade ha) n
    ⟨monomial n s.val, reesAlgebra.monomial_mem.mpr s.property⟩
    (by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using reesAlgebra.monomial_mem_grade s.property)

private theorem native_weighted_chart_coeff_eq
    (J : Ideal R) {a : R} (ha : a ∈ J) (m n : ℕ) {w : reesAlgebra J}
    (hw : w ∈ reesAlgebra.grade J (m • (1 : ℕ))) (s : ↥(J ^ n))
    (h : a ^ n * (w : R[X]).coeff m = a ^ m * s.val) :
    Away.mk (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne_mem_grade ha) m w hw =
      nativeWeightedAwayCoefficient J ha n s := by
  have hw' : w ∈ reesAlgebra.grade J m := by
    simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using hw
  have hmono := reesAlgebra.mem_grade_iff_monomial_coeff.mp hw'
  apply HomogeneousLocalization.val_injective
  simp only [nativeWeightedAwayCoefficient, HomogeneousLocalization.Away.val_mk]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, reesAlgebra.coe_monomialDegreeOne]
  rw [← hmono]
  simp only [monomial_pow, one_mul, monomial_mul_monomial]
  simpa only [show n + m = m + n by omega] using congrArg (monomial (m + n)) h

theorem native_graph_weighted_away_pair_descends
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰) (hb0 : b ∈ R⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰) (n : ℕ) :
    let G := reesAlgebra.grade J
    let f := reesAlgebra.monomialDegreeOne ha
    let g := reesAlgebra.monomialDegreeOne hb
    let l : Away G f →+* Away G (f * g) :=
      awayMap G (reesAlgebra.monomialDegreeOne_mem_grade hb) rfl
    let r : Away G g →+* Away G (f * g) :=
      awayMap G (reesAlgebra.monomialDegreeOne_mem_grade ha) (mul_comm f g)
    ∀ (u : Away G f) (v : Away G g),
      l u = (l (firstNativeReesRatio J ha hb)) ^ n * r v →
      ∃ s : ↥(J ^ n), u = nativeWeightedAwayCoefficient J ha n s ∧
        v = nativeWeightedAwayCoefficient J hb n s := by
  intro G f g l r u v h
  let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
  let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
  obtain ⟨m, y, hy, rfl⟩ := Away.mk_surjective G hf u
  obtain ⟨p, z, hz, rfl⟩ := Away.mk_surjective G hg v
  let f0 : f ∈ (reesAlgebra J)⁰ := original_native_graph_homogeneous_pivot_regular J ha ha0
  let g0 : g ∈ (reesAlgebra J)⁰ := original_native_graph_homogeneous_pivot_regular J hb hb0
  have H : g ^ p * (f ^ n * y) = f ^ m * (g ^ n * z) := by
    let hg1 : g ∈ G (1 • (1 : ℕ)) := by simpa only [one_nsmul] using hg
    have hRatio : firstNativeReesRatio J ha hb = Away.mk G hf 1 g hg1 := rfl
    have hL : (l (Away.mk G hf m y hy)).val =
        Localization.mk (y * g ^ m) (powDen (f * g) m) := by
      simp only [l, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk, powDen]
      rfl
    have hR : (r (Away.mk G hg p z hz)).val =
        Localization.mk (z * f ^ p) (powDen (f * g) p) := by
      simp only [r, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk, powDen]
      rfl
    have hRat : (l (firstNativeReesRatio J ha hb)).val =
        Localization.mk (g * g) (powDen (f * g) 1) := by
      rw [hRatio]
      simp only [l, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
        powDen, pow_one]
      rfl
    have hLoc : (l (Away.mk G hf m y hy)).val =
        (l (firstNativeReesRatio J ha hb)).val ^ n * (r (Away.mk G hg p z hz)).val := by
      simpa only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
        using congrArg (fun x : Away G (f*g) => x.val) h
    exact weighted_actual_overlap_fractions_clear f g y z m p n f0 g0
      (hL.symm.trans (hLoc.trans (congrArg₂ (fun x y => x ^ n * y) hRat hR)))
  have hy' : y ∈ G m := by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using hy
  have hz' : z ∈ G p := by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using hz
  let y₀ : R := (y : R[X]).coeff m
  let z₀ : R := (z : R[X]).coeff p
  have hCross : b ^ p * (a ^ n * y₀) = a ^ m * (b ^ n * z₀) :=
    native_homogeneous_cross_product_coefficient J ha hb m p n hy' hz' H
  have hyI : y₀ ∈ J ^ m := (mem_reesAlgebra_iff J (y : R[X])).mp y.property m
  have hAy : a ^ n * y₀ ∈ J ^ (m + n) := by
    rw [add_comm m n, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha n) hyI
  obtain ⟨s, ⟨hs, hsy, hsz⟩, _⟩ :=
    native_compatible_weighted_numerators_descend_to_original_power J a b ha hb hJ ha0 hbar
      m p n (a ^ n * y₀) (b ^ n * z₀) hAy hCross
  refine ⟨⟨s,hs⟩, ?_, ?_⟩
  · exact native_weighted_chart_coeff_eq J ha m n hy ⟨s,hs⟩ hsy
  · exact native_weighted_chart_coeff_eq J hb p n hz ⟨s,hs⟩ hsz

end
end BiranII.SecondGraphNativeWeightedAwayEqualizer
