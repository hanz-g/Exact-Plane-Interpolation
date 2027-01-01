import BiranIIActualOriginalPropositionFourFiveOnUniversalRoster

/-! Paper II, §1.1: for an actual nonzero integral list with triangular critical k, the printed
d−,d+ are k−1,k if a>0, and k−2,k−1 if a=0 (with the alternate square convention equivalent).
The cutoffs are one larger than these physical degrees. This is an exact equivalence on the same
literal marked jet maps; the square case follows from the already strict actual all-cutoffs
theorem. An unbounded sequence may be restricted to an eventual positive-length tail, so no zero
list is assigned a printed critical degree. -/
namespace BiranII.JointOrdinary
open BiranII EPIShared.ActualAtSitesMatrix
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem original_printed_critical_cutoffs_iff
    {k : Type u} [Field k] {s : ℕ} (p : Fin s → k × k)
    (m : Fin s → ℕ) (c : ℕ)
    (hT : 0 < BiranII.jetLength m) (hc : BiranII.critical (BiranII.jetLength m) c) :
    0 < c ∧
      ((planeExact m p c ∧ planeExact m p (c+1)) ↔
        (planeExact m p (if BiranII.tri c = BiranII.jetLength m then c-1 else c) ∧
          planeExact m p (if BiranII.tri c = BiranII.jetLength m then c else c+1))) := by
  have hcPos : 0 < c := by
    by_contra h
    have hc0 : c=0 := by omega
    subst c
    have hb : BiranII.jetLength m < 1 := hc.2
    omega
  refine ⟨hcPos,?_⟩
  by_cases hEq : BiranII.tri c = BiranII.jetLength m
  · constructor
    · intro h
      have hall := (all_cutoffs_iff hc).mpr
        ⟨h.1,fun hlt => (not_lt_of_ge hEq.ge hlt).elim⟩
      have hh : planeExact m p (c-1) ∧ planeExact m p c := ⟨hall _,h.1⟩
      simpa [hEq] using hh
    · intro h
      have hC : planeExact m p c := by simpa [hEq] using h.2
      have hall := (all_cutoffs_iff hc).mpr
        ⟨hC,fun hlt => (not_lt_of_ge hEq.ge hlt).elim⟩
      exact ⟨hC,hall _⟩
  · simp [hEq]

private theorem positive_length_of_positive_order_norm {s : ℕ}
    (m : Fin s → ℕ) (h : 0 < Real.sqrt (∑ i,(m i : ℝ)^2)) :
    0 < BiranII.jetLength m := by
  by_contra hT
  have hz : BiranII.jetLength m = 0 := by omega
  have hm (i : Fin s) : m i = 0 := by
    have htri : BiranII.tri (m i) ≤ BiranII.jetLength m := by
      unfold BiranII.jetLength
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (BiranII.tri (m j))) (Finset.mem_univ i)
    by_contra hmi
    have hp : 1 ≤ m i := Nat.pos_of_ne_zero hmi
    have ht := BiranII.tri_mono hp
    change 1 ≤ BiranII.tri (m i) at ht
    rw [hz] at htri
    omega
  have hsq : (∑ i,(m i : ℝ)^2) = 0 := by simp [hm]
  rw [hsq,Real.sqrt_zero] at h
  exact (lt_irrefl 0) h

/-- Actual printed d− and d+ tests, including the exactly triangular
case, on genuine positive-length lists. -/
def OriginalPrintedSmallPlaneExactSequence {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (w : Fin s → ℝ) : Prop :=
  ∃ (a : ℕ → Fin s → ℕ) (c : ℕ → ℕ),
    let R (j : ℕ) := Real.sqrt (∑ i,(a j i : ℝ)^2)
    Tendsto R atTop atTop ∧
      (∀ i, Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (w i))) ∧
      ∀ j, 0 < BiranII.jetLength (a j) ∧ BiranII.critical (BiranII.jetLength (a j)) (c j) ∧
        planeExact (a j) p (if BiranII.tri (c j) = BiranII.jetLength (a j) then c j-1 else c j) ∧
        planeExact (a j) p (if BiranII.tri (c j) = BiranII.jetLength (a j) then c j else c j+1)

theorem original_small_plane_printed_sequence_iff
    {k : Type u} [Field k] {s : ℕ} (p : Fin s → k × k) (w : Fin s → ℝ) :
    OriginalPrintedSmallPlaneExactSequence p w ↔ OriginalSmallPlaneExactSequence p w := by
  constructor
  · rintro ⟨a,c,hR,hDir,h⟩
    refine ⟨a,c,hR,hDir,?_⟩
    intro j
    obtain ⟨hT,hc,hL,hU⟩ := h j
    exact ⟨hc,(original_printed_critical_cutoffs_iff p (a j) (c j) hT hc).2.mpr ⟨hL,hU⟩⟩
  · rintro ⟨a,c,hR,hDir,h⟩
    let R (j : ℕ) := Real.sqrt (∑ i,(a j i : ℝ)^2)
    have hR' : Tendsto R atTop atTop := hR
    have hPos : ∀ᶠ j in atTop, 0 < R j :=
      hR'.eventually (eventually_gt_atTop (0 : ℝ))
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 hPos
    let r (j : ℕ) := J+j
    have hId : Tendsto (fun j : ℕ => j) atTop atTop := tendsto_id
    have hr : Tendsto r atTop atTop :=
      tendsto_atTop_mono (fun j => by dsimp only [r]; omega) hId
    refine ⟨fun j=>a (r j),fun j=>c (r j),hR'.comp hr,fun i => (hDir i).comp hr,?_⟩
    intro j
    obtain ⟨hc,hL,hU⟩ := h (r j)
    have hJ' : 0 < R (r j) := hJ (r j) (by dsimp only [r]; omega)
    have hT : 0 < BiranII.jetLength (a (r j)) :=
      positive_length_of_positive_order_norm _ hJ'
    exact ⟨hT,hc,(original_printed_critical_cutoffs_iff p (a (r j)) (c (r j)) hT hc).2.mp ⟨hL,hU⟩⟩

end
end BiranII.JointOrdinary
