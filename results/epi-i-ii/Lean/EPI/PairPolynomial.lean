import EPI.RectanglePolynomial

/-! A polynomial form of the substitution (13.3), including evaluation
at every parameter where its displayed fraction is defined. -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Matrix Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q U L : ℕ}

def J (A B D : Contact → K) (v : Col H Q → K) (e : Contact) : K[X] :=
  ∑ b, C (v b * A e ^ weight b * B e) *
    (binary K H b.1.val).comp (C (D e) * X)

theorem J_coeff (A B D : Contact → K) (v : Col H Q → K) (e : Contact) (k : ℕ) :
    (J A B D v e).coeff k =
    ∑ b, ((binary K H b.1.val).coeff k * factor A B D e (weight b) k) * v b := by
  rw [J,finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul,comp_C_mul_X_coeff,factor]
  ring

theorem J_pair (A B D : Contact → K) (v : Col H Q → K) (g a k) :
    ∑ b, row A B D H g b.1.val b.2.val (.matchAt a k) * v b =
      (J A B D v (g,a,false)).coeff k - (J A B D v (g,a,true)).coeff k := by
  rw [J_coeff,J_coeff,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [row,mul_sub,sub_mul]
  rfl

theorem eval_encode (v : Col H Q → K) (x z : K) :
    eval₂ (evalRingHom x) z (encode v) = ∑ b, v b * x ^ b.1.val * z ^ b.2.val := by
  rw [encode,eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_monomial,coe_evalRingHom,eval_monomial]

theorem term_subst (a t y B : K) (h : 1+t ≠ 0) (b : Col H Q) :
    y * a ^ weight b * B * ((1-t)^b.1.val * (1+t)^(H-b.1.val)) =
    (1+t)^H * B * (y * (a * (1-t) / (1+t)) ^ b.1.val * (a^2) ^ b.2.val) := by
  have hpow : (1+t)^H = (1+t)^(H-b.1.val) * (1+t)^b.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hpow,div_pow,weight,pow_add,pow_mul,mul_pow]
  have hx := pow_ne_zero b.1.val h
  field_simp

theorem J_eval (A B D : Contact → K) (v : Col H Q → K) (e : Contact) (T : K)
    (h : 1+D e*T ≠ 0) :
    (J A B D v e).eval T =
      (1+D e*T)^H * B e *
        eval₂ (evalRingHom (A e * (1-D e*T) / (1+D e*T))) (A e ^ 2) (encode v) := by
  rw [J,eval_finsetSum,eval_encode,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,binary,eval_mul,eval_pow,
    eval_pow,eval_sub,eval_add,eval_one,eval_X]
  exact term_subst _ _ _ _ h _

def Matched (A B D : Contact → K) (v : Col H Q → K) (L : ℕ) : Prop :=
  ∀ g a k, k ≤ L → (J A B D v (g,a,false)).coeff k =
    (J A B D v (g,a,true)).coeff k

theorem has_match {k : ℕ} (hk : k < L) (a : Fin 2) :
    Test.matchAt a (k+1) ∈ tests U L := by
  have a₀ : a ∈ ([0,1] : List (Fin 2)) := by fin_cases a <;> decide
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨a,a₀,?_⟩
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩

theorem valid_test (t : Test) (ht : t ∈ tests U L) :
    match t with
    | .opposite _ _ r l => l < U-2*r
    | .matchAt _ k => k ≤ L := by
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mp hl
  · obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mp hk

theorem full_iff {A B D : Contact → K} (sep : Function.Injective (fun e => -A e))
    (v : Col H Q → K) :
    full A B D H Q U L *ᵥ v = 0 ↔ Weighted A v U ∧ Matched A B D v L := by
  rw [full,fromRows_mulVec]
  constructor
  · intro h
    have hm : main A B D H Q U L *ᵥ v = 0 := funext fun i => congrFun h (.inl i)
    have hc : constants A B D H Q *ᵥ v = 0 := funext fun i => congrFun h (.inr i)
    refine ⟨main_weighted sep v hm,?_⟩
    intro g a k hk
    apply sub_eq_zero.mp
    rw [← J_pair]
    cases k with
    | zero => exact congrFun hc (g,a)
    | succ k =>
      obtain ⟨e,he⟩ := List.mem_iff_get.mp (has_match (U := U) hk a)
      have z := congrFun hm (g,e)
      rw [mulVec_apply_eq_sum] at z
      simpa only [main,of_apply,he,Pi.zero_apply] using z
  rintro ⟨hw,hj⟩
  have eq (g a k) (hk : k ≤ L) :
      ∑ b, row A B D H g b.1.val b.2.val (.matchAt a k) * v b = 0 := by
    rw [J_pair,hj g a k hk,sub_self]
  funext e
  rcases e with ⟨g,i⟩ | ⟨g,a⟩
  · change (main A B D H Q U L *ᵥ v) (g,i) = 0
    rw [mulVec_apply_eq_sum]
    simp only [main,of_apply]
    have ht := List.get_mem (tests U L) i
    cases he : (tests U L).get i with
    | opposite a s r l =>
      rw [he] at ht
      have hz := (weighted_iff A sep v U).mp hw (g,a,s) r l (valid_test _ ht)
      rw [graph_taylor] at hz
      exact hz
    | matchAt a k =>
      rw [he] at ht
      exact eq g a k (valid_test _ ht)
  · change (constants A B D H Q *ᵥ v) (g,a) = 0
    rw [mulVec_apply_eq_sum]
    exact eq g a 0 (Nat.zero_le _)

end
end EPI.Roster.Rect
