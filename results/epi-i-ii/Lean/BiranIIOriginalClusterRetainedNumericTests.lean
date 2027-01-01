import EPI.CriteriaIntersection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Exact arithmetic of the actual retained original order roster.
These are the same three real weight/readback lemmas required by the
original geometric nef proof; the native geometry imports are not
needed for their proofs. -/
namespace BiranII.OriginalClusterRetainedGeometricNef
open EPI.Quartet EPI.Quartet.Cluster
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe w z
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

def originalClusterNearWeight (w : J → Orders) (r : J × Fin 3) : ℕ :=
  (![ (w r.1).p,(w r.1).q,(w r.1).r] : Fin 3 → ℕ) r.2

omit [Fintype J] in
theorem nearWeight_zero (w : J → Orders) (j : J) (h : Criteria.near (w j) = 0)
    (i : Fin 3) : originalClusterNearWeight w (j,i) = 0 := by
  have h' : (w j).p + (w j).q + (w j).r = 0 := h
  have hp : (w j).p = 0 := by omega
  have hq : (w j).q = 0 := by omega
  have hr : (w j).r = 0 := by omega
  fin_cases i <;> simp [originalClusterNearWeight,hp,hq,hr]

theorem actual_original_retained_product_real (n b : I → ℕ) (w y : J → Orders) (keep : J → Bool)
    (hS : Criteria.Supported w keep) :
    let v (n : I → ℕ) (w : J → Orders) := Sum.elim n (fun j => (w j).l)
    let Ret := {j : J // keep j = true} × Fin 3
    (Criteria.product (Criteria.vector n w) (Criteria.vector b y) : ℝ) =
      (∑ i : I ⊕ J, (v n w i : ℝ) * (v b y i : ℝ)) +
        ∑ r : Ret, (originalClusterNearWeight w (r.1.val,r.2) : ℝ) *
          (originalClusterNearWeight y (r.1.val,r.2) : ℝ) := by
  classical
  intro v Ret
  let g (j : J) : ℝ := ∑ i : Fin 3, (originalClusterNearWeight w (j,i) : ℝ) *
    (originalClusterNearWeight y (j,i) : ℝ)
  have hBlock (j : J) :
      (∑ i : Fin 4, (Criteria.tuple (w j) i : ℝ) * (Criteria.tuple (y j) i : ℝ)) =
        ((w j).l : ℝ) * ((y j).l : ℝ) + g j := by
    rw [Fin.sum_univ_succ]
    change _ + _ = _ + g j
    congr 1
  have hRet : (∑ j : {j : J // keep j = true}, g j.val) = ∑ j, g j := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun j : J => keep j = true) g
    have hz : (∑ j : {j : J // ¬keep j = true}, g j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj : keep j.val = false := by
        cases hK : keep j.val
        · rfl
        · exact (j.property hK).elim
      unfold g
      apply Finset.sum_eq_zero
      intro i _
      rw [nearWeight_zero w j.val (hS j.val hj) i, Nat.cast_zero,zero_mul]
    rw [hz,add_zero] at h
    exact h
  have hProd : (∑ r : Ret, (originalClusterNearWeight w (r.1.val,r.2) : ℝ) *
          (originalClusterNearWeight y (r.1.val,r.2) : ℝ)) =
      ∑ j : {j : J // keep j = true}, g j.val := by
    change (∑ r : {j : J // keep j = true} × Fin 3,
      (originalClusterNearWeight w (r.1.val,r.2) : ℝ) *
        (originalClusterNearWeight y (r.1.val,r.2) : ℝ)) = _
    rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i : I, (n i : ℝ)*(b i : ℝ)) +
        ∑ j : J, (∑ i : Fin 4, (Criteria.tuple (w j) i : ℝ) *
          (Criteria.tuple (y j) i : ℝ)) := by
      simp only [Criteria.product,Criteria.vector,
        Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr]
      push_cast
      rfl
    _ = (∑ i : I, (n i : ℝ)*(b i : ℝ)) +
        ((∑ j : J, ((w j).l : ℝ)*((y j).l : ℝ)) + ∑ j : J, g j) := by
      simp_rw [hBlock,Finset.sum_add_distrib]
    _ = _ := by
      simp only [Fintype.sum_sum_type,v,Sum.elim_inl,Sum.elim_inr]
      rw [hProd,hRet,add_assoc]

/-- The sum of the retained three near weights over one original proper
label, using the actual original roster subtype, including the omitted
zero case. The same equality is used in both native nef directions. -/
theorem actual_original_retained_near_indicator_sum [DecidableEq J]
    (w : J → Orders) (keep : J → Bool) (j : J) :
    let Ret := {j : J // keep j = true} × Fin 3
    (∑ r : Ret, (originalClusterNearWeight w (r.1.val,r.2) : ℝ) *
      ((if r.1.val=j then (1 : ℤ) else 0) : ℝ)) =
      if keep j = true then (Criteria.near (w j) : ℝ) else 0 := by
  classical
  intro Ret
  by_cases hK : keep j = true
  · rw [ite_eq_left hK,Fintype.sum_prod_type]
    let jR : {j : J // keep j = true} := ⟨j,hK⟩
    let g (j' : {j : J // keep j = true}) : ℝ :=
      ∑ i : Fin 3, (originalClusterNearWeight w (j'.val,i) : ℝ) *
        ((if j'.val=j then (1 : ℤ) else 0) : ℝ)
    change (∑ j' : {j : J // keep j = true}, g j') = _
    rw [Finset.sum_eq_single_of_mem jR (Finset.mem_univ jR)]
    · simp [g,jR,originalClusterNearWeight,Criteria.near,Fin.sum_univ_three]
    · intro j' _ hj'
      have hn : j'.val ≠ j := fun h => hj' (Subtype.ext h)
      unfold g
      apply Finset.sum_eq_zero
      intro i _
      simp [hn]
  · rw [ite_eq_right hK]
    apply Finset.sum_eq_zero
    intro r _
    have hr : r.1.val ≠ j := fun h =>
      hK ((congrArg keep h).symm.trans r.1.property)
    simp [hr]

theorem retained_product_bound (x s d : ℕ)
    (h : (x : ℝ) ≤ Real.sqrt (s : ℝ) * d) : x^2 ≤ s*d^2 := by
  have hS : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hX : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  have hR : 0 ≤ Real.sqrt (s : ℝ) * d := mul_nonneg (Real.sqrt_nonneg _) hD
  have hh : (x : ℝ)^2 ≤ (Real.sqrt (s : ℝ)*d)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hR hX)
    nlinarith only [hm]
  rw [mul_pow,Real.sq_sqrt hS] at hh
  exact_mod_cast hh

end
end BiranII.OriginalClusterRetainedGeometricNef
