import EPI.RectangleLift

/-! A graph coefficient of order r is the coefficient of (z-X²)^r.
The whole group of weighted rows is equivalent to a single polynomial
divisibility per r. This proof applies in arbitrary characteristic. -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Matrix Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q U L : ℕ}

def graph (v : Col H Q → K) (r : ℕ) : K[X] :=
  ∑ b, monomial (b.1.val+2*(b.2.val-r)) ((b.2.val.choose r : K) * v b)

def reflected (A : Contact → K) : K[X] := (product A).comp (-X)

theorem reflected_eq (A : Contact → K) :
    reflected A = ∏ e, (X - C (-A e)) := by
  rw [reflected,product,prod_comp]
  have h (e : Contact) : (X - C (A e)).comp (-X) = (-1) * (X - C (-A e)) := by
    rw [sub_comp,X_comp,C_comp,map_neg]
    ring
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [show Fintype.card Contact = 20 by decide]
  norm_num

theorem reflected_power (A : Contact → K) (U : ℕ) :
    reflected A ^ U = Cubic.divisor (fun e => -A e) (fun _ => U) := by
  rw [reflected_eq,Cubic.divisor,Finset.prod_pow]

theorem reflected_eval (A : Contact → K) (e : Contact) :
    (reflected A).eval (A e) = den A e := by
  rw [reflected,eval_comp,eval_neg,eval_X]
  rfl

theorem reflected_degree (A : Contact → K) (U : ℕ) :
    (reflected A ^ U).natDegree = 20*U := by
  rw [reflected_power,Cubic.divisor_degree]
  simp [Contact]

theorem reflected_ne (A : Contact → K) (U : ℕ) : reflected A ^ U ≠ 0 := by
  rw [reflected_power]
  exact (Cubic.divisor_monic _ _).ne_zero

theorem graph_bound (v : Col H Q → K) (r : ℕ) :
    (graph v r).natDegree ≤ H + 2*(Q-r) := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_monomial_le _).trans ?_
  omega

theorem graph_out (v : Col H Q → K) {r : ℕ} (hr : Q < r) : graph v r = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Nat.choose_eq_zero_of_lt (by omega : b.2.val < r),Nat.cast_zero,zero_mul,map_zero]

theorem graph_taylor (v : Col H Q → K) (a : K) (r l : ℕ) :
    (taylor (-a) (graph v r)).coeff l =
      ∑ b, raw a b.1.val b.2.val r l * v b := by
  rw [taylor_coeff,graph,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hasseDeriv_monomial,eval_monomial,raw]
  ring

def Weighted (A : Contact → K) (v : Col H Q → K) (U : ℕ) : Prop :=
  ∀ r : ℕ, reflected A ^ (U-2*r) ∣ graph v r

theorem weighted_iff (A : Contact → K) (sep : Function.Injective (fun e => -A e))
    (v : Col H Q → K) (U : ℕ) :
    Weighted A v U ↔ ∀ e r l, l < U-2*r →
      (taylor (-A e) (graph v r)).coeff l = 0 := by
  constructor
  · intro h e r l hl
    have d : (X - C (-A e)) ^ (U-2*r) ∣ graph v r := by
      refine dvd_trans ?_ (h r)
      rw [reflected_power,Cubic.divisor]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
    rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff] at d
    exact d l hl
  intro h r
  rw [reflected_power,Cubic.divisor]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (sep.ne hij)))).pow
  intro e _
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  exact h e r

theorem has_opposite {r l : ℕ} (hl : l < U-2*r) (a : Fin 2) (s : Bool) :
    Test.opposite a s r l ∈ tests U L := by
  have a₀ : a ∈ ([0,1] : List (Fin 2)) := by fin_cases a <;> decide
  have s₀ : s ∈ [false,true] := by cases s <;> decide
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a,a₀,?_⟩
  refine List.mem_flatMap.mpr ⟨s,s₀,?_⟩
  exact List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩

theorem main_weighted {A B D : Contact → K} (sep : Function.Injective (fun e => -A e))
    (v : Col H Q → K) (hv : main A B D H Q U L *ᵥ v = 0) :
    Weighted A v U := by
  rw [weighted_iff _ sep]
  rintro ⟨g,a,s⟩ r l hl
  obtain ⟨e,he⟩ := List.mem_iff_get.mp (has_opposite (L := L) hl a s)
  have z := congrFun hv (g,e)
  rw [mulVec_apply_eq_sum] at z
  simp only [main,of_apply,he,row,Pi.zero_apply] at z
  rw [graph_taylor]
  exact z

end
end EPI.Roster.Rect
