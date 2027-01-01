import BiranIISecondGraphNativeWeightedNumerator
import BiranIISecondGraphWeightedOverlapFraction
import BiranIIOriginalFirstNativeReesOverlapRatios

/-! The exact two homogeneous basic-open restrictions of the marked graph Rees algebra, with the
already checked positive pivot ratio. This is the native chart difference, not the comparison
with derived H¹. -/
namespace BiranII.SecondGraphNativeWeightedAwayDifference
open HomogeneousLocalization
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.SecondGraphNativeWeightedNumerator BiranII.SecondGraphWeightedOverlapFraction
set_option autoImplicit false
noncomputable section
universe u

variable {R : Type u} [CommRing R]

theorem native_weighted_two_away_difference_surjective
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a, b} : Set R) = J) (n : ℕ) :
    let f : reesAlgebra J := reesAlgebra.monomialDegreeOne ha
    let g : reesAlgebra J := reesAlgebra.monomialDegreeOne hb
    let L : Away (reesAlgebra.grade J) f →+* Away (reesAlgebra.grade J) (f * g) :=
      awayMap (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne_mem_grade hb) rfl
    let M : Away (reesAlgebra.grade J) g →+* Away (reesAlgebra.grade J) (f * g) :=
      awayMap (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne_mem_grade ha) (mul_comm f g)
    Function.Surjective (fun p : Away (reesAlgebra.grade J) f × Away (reesAlgebra.grade J) g =>
      L p.1 - (L (firstNativeReesRatio J ha hb)) ^ n * M p.2) := by
  intro f g L M w
  let hf : f ∈ reesAlgebra.grade J 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
  let hg : g ∈ reesAlgebra.grade J 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
  let hfg : f * g ∈ reesAlgebra.grade J (1 + 1) := SetLike.mul_mem_graded hf hg
  obtain ⟨m, x, hx, rfl⟩ := Away.mk_surjective (reesAlgebra.grade J) hfg w
  have hx' : x ∈ reesAlgebra.grade J (m + m) := by
    simpa only [Nat.nsmul_eq_mul, show (1 : ℕ) + 1 = 2 by decide, Nat.mul_two] using hx
  have hf' : f ^ n ∈ reesAlgebra.grade J n := by
    simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using SetLike.pow_mem_graded n hf
  have hxf : x * f ^ n ∈ reesAlgebra.grade J (m + m + n) :=
    SetLike.mul_mem_graded hx' hf'
  obtain ⟨y, hy, z, hz, he⟩ :=
    native_graph_weighted_rees_numerator_split J ha hb hJ m n hxf
  have hy' : y ∈ reesAlgebra.grade J ((m + n) • 1) := by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using hy
  have hz' : z ∈ reesAlgebra.grade J ((m + n) • 1) := by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using hz
  refine ⟨(Away.mk (reesAlgebra.grade J) hf (m + n) y hy',
    Away.mk (reesAlgebra.grade J) hg (m + n) z hz'), ?_⟩
  apply HomogeneousLocalization.val_injective
  simp only [L, M, firstNativeReesRatio, HomogeneousLocalization.val_sub,
    HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk, pow_one]
  simpa only [powDen, pow_one] using weighted_overlap_fraction_difference f g x y z m n he

end
end BiranII.SecondGraphNativeWeightedAwayDifference
