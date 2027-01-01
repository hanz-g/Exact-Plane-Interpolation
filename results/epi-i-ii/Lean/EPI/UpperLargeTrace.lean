import EPI.UpperTrace

/-! Ten independent comparisons on a polynomial of degree at least
nineteen. Ten values and the high coefficients determine the solution. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {N : ℕ}
variable {A B D : Contact → K}

def traceData (N : ℕ) (A : Contact → K) :
    K[X] →ₗ[K] ((Fin 5 × Fin 2 → K) × (Fin (N-19) → K)) where
  toFun f := (fun i => f.eval (A (i.1,i.2,false)),fun i => f.coeff (i.val+20))
  map_add' f g := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact eval_add
    · exact coeff_add _ _ _
  map_smul' c f := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact eval_smul c f _
    · exact AddMonoidAlgebra.coeff_smul_apply c f _

theorem determine (reg : Regular A) (hb : ∀ e, B e ≠ 0)
    {f : K[X]} (h : values A B f) (b : f.natDegree ≤ N) (z : traceData N A f = 0) :
    f = 0 := by
  have a (e : Contact) : f.eval (A e) = 0 := by
    rcases e with ⟨g,i,t⟩
    have v : f.eval (A (g,i,false)) = 0 := congrFun (congrArg Prod.fst z) (g,i)
    cases t
    · exact v
    have e := h g i
    rw [v,zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (hb _)
  have l : f.natDegree ≤ 19 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases u : N < i
    · exact coeff_eq_zero_of_natDegree_lt (b.trans_lt u)
    have e : f.coeff (i-20+20) = 0 :=
      congrFun (congrArg Prod.snd z) ⟨i-20,by omega⟩
    rwa [show i-20+20 = i by omega] at e
  have d : product A ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => dvd_iff_isRoot.mpr (a i))
    intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (reg.injective.ne hij)))
  by_contra n
  have g := (natDegree_le_of_dvd d n).trans l
  rw [product_degree] at g
  omega

theorem trace_large (reg : Regular A) (hb : ∀ e, B e ≠ 0)
    (D : Contact → K) (N : ℕ) (n : 19 ≤ N) :
    finrank K (Space A B D N 0 0 0) + 10 ≤ N+1 := by
  let f := (traceData N A).comp (restriction A B D N 0 0 0)
  have t : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v z
    have h := (const_iff _).mp ((member reg _).mp v.property).2
    have k := determine reg hb h
      (show (Rect.graph v.val 0).natDegree ≤ N by simpa using graph_bound v.val 0) z
    apply Subtype.ext
    apply encode_injective
    change encode v.val = encode (0 : Col N 0 → K)
    rw [Edge.one_variable v.val,k,map_zero]
    exact (map_zero (encodeLinear K N 0)).symm
  have g := LinearMap.finrank_le_finrank_of_injective t
  rw [finrank_prod,finrank_pi,finrank_pi] at g
  simp only [Fintype.card_prod,Fintype.card_fin] at g
  omega

end
end EPI.Roster.Upper
