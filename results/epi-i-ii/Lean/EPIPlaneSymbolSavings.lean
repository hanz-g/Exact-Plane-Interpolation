import EPIPlaneSymbolIncidence

/-! Exact saving compared to the one-chart matrix, with no assumption on
tangent directions or on positivity of the residual. -/
namespace EPI.Incidence.Coble.TwoWeights.CentralJets
noncomputable section
set_option autoImplicit false
open BiranII Module EPIShared.ActualAtSitesMatrix MarkedSlice
open EPIOneMarkedRees EPI.PolynomialJet Image Bridge Smoothing Seam
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {A : Div} {f : Bin K}

theorem length_row (m n : ℕ) :
    lengthAt m n + tri m = m*(n+1) + tri (m-(n+1)) := by
  unfold lengthAt
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [Nat.mul_add,Nat.mul_sub,tri_double,tri_double,tri_double,Nat.mul_add 2,tri_double]
  rcases le_or_gt m n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (show m ≤ m+k+1 by omega),zero_mul,add_zero]
    have a : (m+k)*(m+k+1) = k*(k+1)+m*m+m+2*m*k := by ring
    rw [a,add_assoc (k*(k+1)),add_assoc (k*(k+1)),Nat.add_sub_cancel_left]
    ring
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m from h)
    subst m
    rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (show n ≤ n+1+k by omega),zero_mul, Nat.sub_zero]
    ring

def saving (m n : ℕ) := tri (m-1) - tri (m-(n+1))

theorem row_saving (m n : ℕ) :
    lengthAt m n + saving m n = n*m := by
  have a : tri m = tri (m-1) + m := by
    cases m with
    | zero => rfl
    | succ m => rw [Nat.add_sub_cancel,tri_step]; omega
  have b := length_row m n
  rw [Nat.mul_succ,mul_comm m n] at b
  have c := tri_mono (show m-(n+1) ≤ m-1 by omega)
  unfold saving
  omega

theorem saved_rows (U : Actual v A f) (D : Div) (a : ℕ) :
    finrank K (Blocks v f A D a) +
      (∑ l : Ten, ∑ j : Fin a, saving (ordersOf A l) (depth A D l j)) =
      finrank K (ShortRows K A D a) := by
  rw [blocks_size U,short_size,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => row_saving _ _

end
end EPI.Incidence.Coble.TwoWeights.CentralJets
