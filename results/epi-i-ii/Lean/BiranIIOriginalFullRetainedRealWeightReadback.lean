import BiranIIOriginalClusterRetainedNumericTests
import EPI.AsymptoticNef

/-! Exact arbitrary real incoming/replacement coordinate readback for
the full retained original roster (the v=1 branch). The labels are not
renumbered: the proper entry is 0 and the three near entries are
Fin.succ. This supplies the numerical side of the actual native real
class in the relative-nef-neighborhood argument. -/
namespace BiranII.OriginalFullRetainedRealWeightReadback
open EPI.Quartet EPI.Quartet.Cluster
open BiranII.OriginalClusterRetainedGeometricNef
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe w z
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

abbrev FullRetJ (J : Type z) := {_j : J // (true : Bool) = true}
abbrev FullRet (J : Type z) := FullRetJ J × Fin 3

def actualFullProperWeight (x : EPI.Quartet.Asymptotic.Input I J) : I ⊕ J → ℝ :=
  Sum.elim (fun i => x (.inl i)) (fun j => x (.inr (j,0)))

def actualFullNearWeight (x : EPI.Quartet.Asymptotic.Input I J) (r : FullRet J) : ℝ :=
  x (.inr (r.1.val,r.2.succ))

private def fullRetEquiv : FullRetJ J ≃ J where
  toFun := Subtype.val
  invFun j := ⟨j,rfl⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

theorem actual_original_full_retained_real_pair (x : EPI.Quartet.Asymptotic.Input I J)
    (n : I → ℕ) (w : J → Orders) :
    EPI.Quartet.Asymptotic.pair x (Criteria.vector n w) =
      (∑ i : I ⊕ J, actualFullProperWeight x i *
        ((Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ)) +
      ∑ r : FullRet J, actualFullNearWeight x r *
        (originalClusterNearWeight w (r.1.val,r.2) : ℝ) := by
  classical
  let g (j : J) : ℝ := ∑ i : Fin 3, x (.inr (j,i.succ)) *
    (originalClusterNearWeight w (j,i) : ℝ)
  have hBlock (j : J) :
      (∑ i : Fin 4, x (.inr (j,i)) * (Criteria.tuple (w j) i : ℝ)) =
        x (.inr (j,0)) * ((w j).l : ℝ) + g j := by
    rw [Fin.sum_univ_succ]
    change _ + _ = _ + g j
    congr 1
  have hProd : (∑ r : FullRet J, actualFullNearWeight x r *
        (originalClusterNearWeight w (r.1.val,r.2) : ℝ)) = ∑ j, g j := by
    change (∑ r : FullRetJ J × Fin 3, x (.inr (r.1.val,r.2.succ)) *
      (originalClusterNearWeight w (r.1.val,r.2) : ℝ)) = _
    rw [Fintype.sum_prod_type]
    exact (fullRetEquiv (J:=J)).sum_comp g
  calc
    _ = (∑ i : I, x (.inl i) * (n i : ℝ)) +
        ∑ j : J, ∑ i : Fin 4, x (.inr (j,i)) * (Criteria.tuple (w j) i : ℝ) := by
      simp only [EPI.Quartet.Asymptotic.pair,Criteria.vector,
        Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr]
    _ = (∑ i : I, x (.inl i) * (n i : ℝ)) +
        ((∑ j : J, x (.inr (j,0)) * ((w j).l : ℝ)) + ∑ j, g j) := by
      simp_rw [hBlock,Finset.sum_add_distrib]
    _ = _ := by
      simp only [actualFullProperWeight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      rw [hProd,add_assoc]

omit [Fintype I] in
theorem actual_original_full_retained_real_near_indicator [DecidableEq J]
    (x : EPI.Quartet.Asymptotic.Input I J) (j : J) :
    (∑ r : FullRet J, actualFullNearWeight x r *
      ((if r.1.val=j then (1 : ℤ) else 0) : ℝ)) = EPI.Quartet.Asymptotic.spread x j := by
  classical
  rw [Fintype.sum_prod_type]
  let jR : FullRetJ J := ⟨j,rfl⟩
  let g (j' : FullRetJ J) : ℝ := ∑ i : Fin 3, x (.inr (j'.val,i.succ)) *
    ((if j'.val=j then (1 : ℤ) else 0) : ℝ)
  change (∑ j' : FullRetJ J, g j') = _
  rw [Finset.sum_eq_single_of_mem jR (Finset.mem_univ jR)]
  · simp [g,jR,EPI.Quartet.Asymptotic.spread,Fin.sum_univ_three]
  · intro j' _ hj'
    have hn : j'.val ≠ j := fun h => hj' (Subtype.ext h)
    unfold g
    apply Finset.sum_eq_zero
    intro i _
    simp [hn]

end
end BiranII.OriginalFullRetainedRealWeightReadback
