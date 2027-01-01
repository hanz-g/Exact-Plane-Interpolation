import EPI.CollisionGeneric

/-! The restriction of the first derivative to the central kernel is independent of a splitting. The lift rule includes the sign. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

namespace Split
variable (s t : Split J) (F : ∀ j, V →ₗ[K] Layer K j)

theorem derivative (k : ℕ) (x : V) (i : Fin k) :
    s.reduced F k 1 x i = s.row i.val (J (i.val+1) (F (i.val+1) x)) := by
  change s.row i.val (collisionSeries F J (1+i.val) x) = _
  rw [add_comm 1]
  rfl

theorem derivative_agree (hk : previous J k = ⊤) (x : V) (hx : x ∈ ker (s.reduced F k 0)) :
    s.reduced F k 1 x = t.reduced F k 1 x := by
  funext i
  rw [s.derivative,t.derivative]
  apply s.agree t
  by_cases e : i.val+1 < k
  · have u := (s.special F k x).mp hx _ e
    rw [symbolKernel,mem_ker,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at u
    exact u
  · rw [show i.val+1 = k from by omega,hk]
    exact Submodule.mem_top

theorem obstruction_agree (hk : previous J k = ⊤) :
    firstRank (s.reduced F k) = firstRank (t.reduced F k) := by
  have u := s.same_special F t k
  have eq : (ker (s.reduced F k 0)).map (s.reduced F k 1) =
      (ker (t.reduced F k 0)).map (t.reduced F k 1) := by
    rw [← u]
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(s.derivative_agree t F hk x hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,s.derivative_agree t F hk x hx⟩
  unfold firstRank firstRow
  rw [Submodule.map_comp,Submodule.map_comp,eq,u]

theorem lift_formula {z : Z} {u : Layer K j} (hu : z + J j u ∈ previous J j) :
    s.row j z = - (symbolKernel J j).mkQ u := by
  have e := s.earlier _ _ hu
  rw [map_add,s.pivot] at e
  exact eq_neg_of_add_eq_zero_left e

theorem first_lift (k : ℕ) (x : V) (i : Fin k) (u : Layer K i.val)
    (hu : J (i.val+1) (F (i.val+1) x) + J i.val u ∈ previous J i.val) :
    s.reduced F k 1 x i = - (symbolKernel J i.val).mkQ u := by
  rw [s.derivative]
  exact s.lift_formula hu

theorem lift_exists (hk : previous J k = ⊤) (x : V) (hx : x ∈ ker (s.reduced F k 0))
    (i : Fin k) : ∃ u : Layer K i.val,
      J (i.val+1) (F (i.val+1) x) + J i.val u ∈ previous J i.val := by
  have z : J (i.val+1) (F (i.val+1) x) ∈ previous J (i.val+1) := by
    by_cases e : i.val+1 < k
    · have u := (s.special F k x).mp hx _ e
      rwa [symbolKernel,mem_ker,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at u
    · rw [show i.val+1 = k from by omega,hk]
      exact Submodule.mem_top
  rw [previous] at z
  obtain ⟨y,hy,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp z
  refine ⟨-w,?_⟩
  rwa [← e,map_neg,add_neg_cancel_right]

end Split

end
end EPI.Collision
