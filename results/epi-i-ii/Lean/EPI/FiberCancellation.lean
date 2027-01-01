import EPI.ContactOrder

/-! Cancellation of the twenty singular fibers of the adjugate.
Only the weighted orders on the old graph and separation are used. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q t : ℕ}

def fiber (b : K) : Plane K := X - C (C (b^2))

theorem fiber_prime (b : K) : Prime (fiber b) := prime_X_sub_C _

theorem fiber_dvd (b : K) (p : Plane K) :
    fiber b ∣ p ↔ p.eval (C (b^2)) = 0 := dvd_iff_isRoot

theorem lift_at (b : K) (p : K[X]) :
    (zMap K p).eval (C b) = C (p.eval b) := by
  rw [z_eval,comp_C]

variable (a : Contact → K)

theorem delta_fibers : zMap K (delta a) = ∏ e, fiber (a e) := by
  rw [delta,product,map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [map_sub,zMap,coe_mapRingHom,map_X,map_C,fiber]

theorem fiber_norm (e : Contact) : fiber (a e) ∣ zMap K (delta a) := by
  rw [delta_fibers]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ e)

theorem fiber_r₀ (e : Contact) (hn : den a e ≠ 0) :
    ¬fiber (a e) ∣ r₀ a (zMap K) 1 (C X) := by
  rw [fiber_dvd]
  intro h
  have s := congrArg (eval (a e)) h
  rw [r₀,mul_one,eval_sub,eval_mul,eval_C,lift_at,lift_at,eval_sub,
    eval_mul,eval_X,eval_C,eval_C,eval_zero] at s
  have n := (on_graph a (a e)).2.2.1
  rw [r₀,mul_one,coe_evalRingHom] at n
  apply pow_ne_zero 2 hn
  rw [den,← n]
  linear_combination s

theorem fiber_r₁ (e : Contact) :
    fiber (a e) ∣ r₁ a (zMap K) 1 (C X) -
      r₀ a (zMap K) 1 (C X) * zMap K (C (a e)) := by
  have h := (on_graph a (a e)).1
  rw [s₀,mul_one,coe_evalRingHom,at_branch,zero_pow (by decide : 2 ≠ 0)] at h
  have q := congrArg (C : K →+* K[X]) h
  rw [map_add,map_mul,map_zero] at q
  rw [fiber_dvd,r₁,r₀,mul_one,mul_one,eval_sub,eval_sub,eval_mul,eval_mul,
    eval_mul,eval_sub,eval_mul,eval_C,lift_at,lift_at,lift_at,lift_at,eval_C,eval_X,map_pow]
  linear_combination (X - C (a e)) * q

theorem fiber_graph (e : Contact) :
    fiber (a e)^2 ∣ zMap K X * (r₀ a (zMap K) 1 (C X))^2 -
      (r₁ a (zMap K) 1 (C X))^2 := by
  rw [backward_graph]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (fiber_norm a e) 2) _

theorem fiber_order (v : Col H Q → K) (e : Contact) (hn : den a e ≠ 0)
    (h : AtContact v (a e) t) : fiber (a e)^t ∣ backward a v :=
  prime_order v h (zMap K) (fiber_prime _) _ _ (fiber_r₀ a e hn)
    (fiber_r₁ a e) (fiber_graph a e)

def OldOrder (v : Col H Q → K) (t : ℕ) : Prop := ∀ e, AtContact v (a e) t

theorem remove_fibers (sep : Function.Injective (fun e => a e ^ 2)) (hn : ∀ e, den a e ≠ 0)
    (v : Col H Q → K) (h : OldOrder a v t) :
    zMap K (delta a ^ t) ∣ backward a v := by
  rw [map_pow,delta_fibers,← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime ?_ (fun e _ => fiber_order a v e (hn e) (h e))
  intro i _ j _ hij
  apply IsCoprime.pow
  apply isCoprime_X_sub_C_of_isUnit_sub
  rw [← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (sep.ne hij))).map C

theorem remove_degree [CharZero K] {P : ℕ} (v : Col H Q → K) (g : Plane K)
    (hq : Q + 20*H = P + 20*t) (he : backward a v = zMap K (delta a ^ t) * g) :
    Bidegree H P g := by
  apply bidegree_divide _ (pow_ne_zero _ (delta_ne a)) he
  rw [natDegree_pow,delta_degree,mul_comm t,← hq]
  exact backward_degree a v

theorem exists_reduced [CharZero K] {P : ℕ}
    (sep : Function.Injective (fun e => a e ^ 2)) (hn : ∀ e, den a e ≠ 0)
    (v : Col H Q → K) (h : OldOrder a v t) (hq : Q + 20*H = P + 20*t) :
    ∃! w : Col H P → K, backward a v = zMap K (delta a ^ t) * encode w := by
  obtain ⟨g,hg⟩ := remove_fibers a sep hn v h
  have hb := remove_degree a v g hq hg
  refine ⟨read H P g,by dsimp only;rw [encode_read hb,hg],?_⟩
  intro w hw
  apply encode_injective
  rw [encode_read hb]
  exact mul_left_cancel₀ ((map_ne_zero_iff _ z_injective).mpr (pow_ne_zero _ (delta_ne a)))
    (hw.symm.trans hg)

end
end EPI.Roster.Transform
