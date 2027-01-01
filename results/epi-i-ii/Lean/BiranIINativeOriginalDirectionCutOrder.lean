import BiranIINativeOriginalDirectionGlobalWeightedSection

/-! Every row of the original ordinary strict equation is read in the
same native chart. The monomial indices after cancellation are injective
on the actual input order support. This gives the full directional fat
quotient order test at the zero slope (either original pivot), not just
the restriction to its exceptional line. -/
namespace BiranII.NativeOriginalDirectionCutOrder
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup EPI.PolynomialJet MvPolynomial
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open BiranII.NativeOriginalDirectionGlobalWeightedSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem cut_index_injective (i : Fin 2) (ℓ : ℕ)
    {d e : Fin 2 →₀ ℕ} (hd : ℓ ≤ d.degree) (he : ℓ ≤ e.degree)
    (h : index (d.degree-ℓ) (d i.rev) = index (e.degree-ℓ) (e i.rev)) :
    d = e := by
  obtain ⟨h0,h1⟩ := index_eq.mp h
  have hdeg : d.degree = e.degree := by omega
  rw [degree_eq,degree_eq] at hdeg
  apply Finsupp.ext
  intro a
  fin_cases i <;> fin_cases a <;> simp_all

theorem actual_direction_cut_coefficient
    (k : Type u) [Field k] (i : Fin 2) (ℓ : ℕ) (q : EPIOneMarkedRees.R k)
    (hOrd : ∀ d ∈ q.support, ℓ ≤ d.degree)
    (d : Fin 2 →₀ ℕ) (hd : d ∈ q.support) :
    (cut i ℓ q).coeff (index (d.degree-ℓ) (d i.rev)) = q.coeff d := by
  classical
  rw [cut]
  simp only [← index_monomial,coeff_sum,coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e he hne
    exact ite_eq_right (fun h => hne (cut_index_injective i ℓ (hOrd e he) (hOrd d hd) h))
  · intro hf
    exact (hf hd).elim

theorem actual_direction_cut_origin_order
    (k : Type u) [Field k] (i : Fin 2) (ℓ n : ℕ) (q : EPIOneMarkedRees.R k)
    (hOrd : ∀ d ∈ q.support, ℓ ≤ d.degree) :
    cut i ℓ q ∈ markedIdeal ((0 : k),0)^n ↔
      ∀ d ∈ q.support, ℓ+n ≤ d.degree+d i.rev := by
  classical
  have hGen : markedGenerator ((0 : k),0) = (fun j : Fin 2 => (X j : EPIOneMarkedRees.R k)) := by
    funext j
    have hz : markCoordinate ((0 : k),0) j = 0 := by
      fin_cases j <;> rfl
    rw [markedGenerator,hz,map_zero,sub_zero]
  have hI : markedIdeal ((0 : k),0) = idealOfVars (Fin 2) k := by
    rw [markedIdeal,hGen,idealOfVars]
  rw [hI,mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    have hOrd' := hOrd d hd
    by_contra! hbad
    have he : (index (d.degree-ℓ) (d i.rev)).degree < n := by
      rw [index_degree]
      omega
    exact (mem_support_iff.mp hd)
      ((actual_direction_cut_coefficient k i ℓ q hOrd d hd).symm.trans (h _ he))
  · intro h e he
    rw [cut]
    simp only [← index_monomial,coeff_sum,coeff_monomial]
    apply Finset.sum_eq_zero
    intro d hd
    have hOrd' := hOrd d hd
    have hbound := h d hd
    have hne : index (d.degree-ℓ) (d i.rev) ≠ e := by
      intro hx
      rw [← hx,index_degree] at he
      omega
    rw [ite_eq_right hne]

theorem actual_original_first_direction_zero_slope_all_rows
    (k : Type u) [Field k] (p : k × k) (i : Fin 2)
    (ℓ n : ℕ) (f : EPIOneMarkedRees.R k) (hOrder : f ∈ markedIdeal p ^ ℓ) :
    directionJetZero p i (0 : k) n (originalDirectionWeightedCoefficient p i ℓ f hOrder) ↔
      ∀ d ∈ (EPI.PolynomialJet.shift p f).support, ℓ+n ≤ Finsupp.degree d+d i.rev := by
  have hCut := actual_original_direction_global_section_strict_jet k p i 0 ℓ n f hOrder
  rw [strict,EPI.Incidence.Coble.Smoothing.atPoint_eq] at hCut
  have hOrd : ∀ d ∈ (EPI.PolynomialJet.shift p f).support, ℓ ≤ Finsupp.degree d := by
    intro d hd
    exact le_of_not_gt (fun h => mem_support_iff.mp hd (EPI.Incidence.Coble.low hOrder d h))
  exact hCut.trans (actual_direction_cut_origin_order k i ℓ n (EPI.PolynomialJet.shift p f) hOrd)

end
end BiranII.NativeOriginalDirectionCutOrder
