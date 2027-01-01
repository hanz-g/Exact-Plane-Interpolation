import EPIPaperISexticOriginalAMarkedPairFibreValues

/-! The genuine extension of the marked maximal ideal is the two-value kernel. -/
noncomputable section
open scoped Polynomial
namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem originalAMarkedPairEval_on_image (i : ActualE0PairIndex)
    (a : AffineImageRing K) :
    originalAMarkedPairEval K i (actualImageFactorRing K a) =
      (originalAMarkedResidue K i a, originalAMarkedResidue K i a) := by
  change (originalOrderedABranchRead K (false, i) (actualImageFactorRing K a),
    originalOrderedABranchRead K (true, i) (actualImageFactorRing K a)) = _
  exact Prod.ext rfl (originalANormalization_pairRead K i a).symm

/-- It is the extension of the original maximal ideal, not just its radical. -/
theorem originalAMarkedPairEval_ker (i : ActualE0PairIndex) :
    RingHom.ker (originalAMarkedPairEval K i).toRingHom =
      (imagePoint K i).asIdeal.map (actualImageFactorRing K) := by
  classical
  let f := actualImageFactorRing K
  let m := (imagePoint K i).asIdeal
  let e := (originalAMarkedPairEval K i).toRingHom
  let r := originalAMarkedResidue K i
  change RingHom.ker e = m.map f
  have hr : ∀ a : AffineImageRing K, a ∈ m ↔ r a = 0 := by
    intro a
    change a ∈ (imagePoint K i).asIdeal ↔ originalAMarkedResidue K i a = 0
    rw [← originalAMarkedResidue_ker K i]
    exact RingHom.mem_ker
  apply le_antisymm
  · intro b hb
    have hb₀ : e b = 0 := RingHom.mem_ker.mp hb
    have hbL : originalOrderedABranchRead K (false, i) b = 0 :=
      congrArg (fun x : K × K => x.1) hb₀
    have hbR : originalOrderedABranchRead K (true, i) b = 0 :=
      congrArg (fun x : K × K => x.2) hb₀
    let w : ActualE0PairIndex → K := fun j => if j = i then 1 else 0
    obtain ⟨s, hs⟩ := originalABranchValues_surjective K (fun j => w j.2)
    obtain ⟨a, ha⟩ := originalA_exists_image_of_equal_pairs K s
      (fun j => (hs (false, j)).trans (hs (true, j)).symm)
    have hL (j : ActualE0PairIndex) : originalOrderedABranchRead K (false, j) (f a) = w j :=
      (congrArg (originalOrderedABranchRead K (false, j)) ha).trans (hs (false, j))
    have hR (j : ActualE0PairIndex) : originalOrderedABranchRead K (true, j) (f a) = w j :=
      (congrArg (originalOrderedABranchRead K (true, j)) ha).trans (hs (true, j))
    have hw : w i = 1 := ite_eq_left rfl
    have ha₁ : r a = 1 := (hL i).trans hw
    obtain ⟨c, hc⟩ := originalA_exists_image_of_equal_pairs K (f a * b) (by
      intro j
      rw [map_mul, map_mul, hL j, hR j]
      by_cases hj : j = i
      · subst j
        rw [hbL, hbR]
      · have hwj : w j = 0 := ite_eq_right hj
        rw [hwj, zero_mul, zero_mul])
    have hc₀ : r c = 0 := calc
      r c = originalOrderedABranchRead K (false, i) (f c) := rfl
      _ = originalOrderedABranchRead K (false, i) (f a * b) :=
        congrArg (originalOrderedABranchRead K (false, i)) hc
      _ = 0 := by rw [map_mul, hbL, mul_zero]
    have hm₁ : (1 - a : AffineImageRing K) ∈ m := (hr _).2 (by
      rw [map_sub, map_one, ha₁, sub_self])
    have hm₂ : c ∈ m := (hr _).2 hc₀
    have h₁ : f (1 - a) * b ∈ m.map f :=
      (m.map f).mul_mem_right b (Ideal.mem_map_of_mem f hm₁)
    have h₂ : f c ∈ m.map f := Ideal.mem_map_of_mem f hm₂
    have hsum : f (1 - a) * b + f c = b := by
      rw [map_sub, map_one, hc, sub_mul, one_mul, sub_add_cancel]
    exact (congrArg (fun x : SrcA K => x ∈ m.map f) hsum).mp ((m.map f).add_mem h₁ h₂)
  · apply (Ideal.map_le_iff_le_comap).2
    intro a ha
    change f a ∈ RingHom.ker e
    apply RingHom.mem_ker.mpr
    change originalAMarkedPairEval K i (actualImageFactorRing K a) = (0 : K × K)
    rw [originalAMarkedPairEval_on_image K i]
    have hz : originalAMarkedResidue K i a = 0 := (hr a).1 ha
    exact Prod.ext hz hz

end EPIPaperISexticProj
