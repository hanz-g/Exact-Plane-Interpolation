import EPI.EdgeWitness

/-! Vanishing at equality of the second degree estimate. The quotient after
removal of the opposite divisor is constant, and the two evaluations
force that constant to vanish. -/
namespace EPI.Roster.Edge
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {H k : ℕ}

theorem one_variable (w : Col H 0 → K) :
    encode w = C (Rect.graph w 0) := by
  rw [encode,Rect.graph,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem one_variable_J (w : Col H 0 → K) (A B D : Contact → K) (e : Contact) (T : K)
    (h : 1+D e*T ≠ 0) :
    (J A B D w e).eval T =
      (1+D e*T)^H * B e * (Rect.graph w 0).eval (argument A D T e) := by
  rw [J_eval A B D w e T h,one_variable,eval₂_C]
  rfl

theorem constant_quotient (A : Contact → K) (w : Col (20*k) 0 → K)
    (wt : Weighted A w k) : ∃ c : K, Rect.graph w 0 = reflected A ^ k * C c := by
  have t := wt 0
  rw [Nat.mul_zero,Nat.sub_zero] at t
  obtain ⟨h,eq⟩ := t
  by_cases hh : h = 0
  · exact ⟨0,by rw [map_zero,← hh];exact eq⟩
  have b := graph_bound w 0
  rw [eq,natDegree_mul (reflected_ne _ _) hh,reflected_degree] at b
  exact ⟨h.coeff 0,by rw [← eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega)];exact eq⟩

theorem reflected_zero (A : Contact → K) (e : Contact) :
    (reflected A).eval (-A e) = 0 := by
  rw [reflected_eq,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [eval_sub,eval_X,eval_C,sub_self])

theorem reflected_away (A : Contact → K) {x : K} (h : ∀ e, x ≠ -A e) :
    (reflected A).eval x ≠ 0 := by
  rw [reflected_eq,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (h e)


variable (K) [CharZero K] [IsAlgClosed K]

theorem unmatched (hk : 0 < k) (w : Col (20*k) 0 → K) (wt : Weighted (coords K) w k)
    (hm : ∀ L, Matched (coords K) (prefactor (coords K) (phi (coords K)) k 0)
      (scale (coords K)) w L) : encode w = 0 := by
  let A := coords K
  let B := prefactor A (phi A) k 0
  let D := scale A
  have e : J A B D w a = J A B D w b := by
    ext l
    exact hm l 0 0 l le_rfl
  obtain ⟨T,ha,hb,l,r⟩ := exists_parameter K
  have he := congrArg (eval T) e
  obtain ⟨c,hc⟩ := constant_quotient A w wt
  rw [one_variable_J w A B D a T ha,one_variable_J w A B D b T hb,hc,
    eval_mul,eval_mul,eval_pow,eval_pow,l,reflected_zero,zero_pow hk.ne',zero_mul,
    mul_zero,eval_C] at he
  have nb : B b ≠ 0 := inv_ne_zero (mul_ne_zero
    (zpow_ne_zero _ ((coords_regular K).den_ne b)) (pow_ne_zero _ (phi_unit K b)))
  have z : c = 0 := by
    by_contra hn
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) nb)
      (mul_ne_zero (pow_ne_zero _ (reflected_away A r)) hn) he.symm
  rw [one_variable,hc,z,map_zero,mul_zero,map_zero]

theorem critical_ruled (hk : 0 < k) :
    ruled (coords K) (phi (coords K)) (20*k) (380*k) (39*k) 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have reg := coords_regular K
  obtain ⟨w,hw,_⟩ := exists_reduced (P:=0) (coords K) reg.separated reg.den_ne v hv.1
    (by omega)
  have wt := opposite_weighted reg v w hw
  rw [show 2*(20*k)-39*k = k by omega] at wt
  have z := unmatched K hk w wt
    (transported_match reg (phi_unit K) v w hv.1 hv.2 hw (k : ℤ) (by omega))
  rw [z,mul_zero] at hw
  exact (backward_injective (coords K)) (hw.trans
    (map_zero (backwardLinear (coords K) (20*k) (380*k))).symm)


open EPIShared.ActualAtSitesMatrix

theorem critical_dimension (hk : 0 < k) :
    genericDim (fun _ : Fin 10 => 721*k) (2280*k+1) = 0 := by
  have b := Direct.plane_le_target (0 : Direct.Ω) (d:=2280*k) (m:=721*k)
    (t:=39*k) (h:=20*k) (w:=0) (by omega) (by omega) (by omega)
  rw [Direct.target,show Direct.param (0 : Direct.Ω) = coords Direct.Ω by ext;exact add_zero _,
    show 2280*k/6 = 380*k by omega,critical_ruled _ hk] at b
  simpa using b

theorem closed_dimension {d m : ℕ} (hm : m ≠ 0) (h : 721*d ≤ 2280*m) :
    genericDim (fun _ : Fin 10 => m) (d+1) = 0 := by
  rcases h.eq_or_lt with e|l
  · have r : 721 ∣ m := Nat.Coprime.dvd_of_dvd_mul_left
      (show Nat.Coprime 721 2280 by decide) ⟨d,e.symm⟩
    obtain ⟨j,rfl⟩ := r
    rw [show d = 2280*j by omega]
    exact critical_dimension (by omega)
  exact Direct.negative_dimension l

end
end EPI.Roster.Edge
