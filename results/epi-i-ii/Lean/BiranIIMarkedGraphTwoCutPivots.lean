import BiranIIOriginalTauRatioGraphPowers
import Mathlib.Tactic.FinCases

/-! The exact original graph ideal generators after the parameter quotient
and the selected scalar map. -/
namespace BiranII.MarkedGraphTwoCutPivots
open BiranII.OriginalTauRatioGraphPowers
set_option autoImplicit false
noncomputable section
universe u

theorem literal_fin_two_range {R : Type u} (x : Fin 2 → R) :
    Set.range x = {x 0,x 1} := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩

theorem actual_marked_graph_two_cut_pivots
    {C A B T : Type u} [CommRing C] [CommRing A] [CommRing B] [CommRing T]
    (φ : MvPolynomial (Fin 2) C →+* A) (axis : Fin 2 → C)
    (f : A →+* B) (g : B →+* T) (J : Ideal A)
    (hJ : J = (RingHom.ker (MvPolynomial.eval axis)).map φ) :
    let x₀ (i : Fin 2) := f (φ (MvPolynomial.X i - MvPolynomial.C (axis i)))
    let x (i : Fin 2) := g (x₀ i)
    Ideal.span (Set.range x₀) = J.map f ∧
    Ideal.span (Set.range x) = (J.map f).map g ∧
    Ideal.span ({x 0,x 1} : Set T) = (J.map f).map g := by
  intro x₀ x
  have h₀ : Ideal.span (Set.range x₀) = J.map f := by
    rw [hJ,ratio_graph_eval_kernel,Ideal.map_map,Ideal.map_span,← Set.range_comp']
    rfl
  have h : Ideal.span (Set.range x) = (J.map f).map g := by
    rw [←h₀,Ideal.map_span,← Set.range_comp']
  exact ⟨h₀,h,(congrArg Ideal.span (literal_fin_two_range x)).symm.trans h⟩

end
end BiranII.MarkedGraphTwoCutPivots
