import EPI.CollisionSplitting

/-! The row change is invertible once the original jet map has reached its full target. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

namespace Split
variable (s : Split J)

def collect (k : ℕ) : Z →ₗ[K] Rows J k := LinearMap.pi fun i => s.row i.val

theorem detects {z : Z} (hz : z ∈ previous J k) (h : ∀ j < k, s.row j z = 0) : z = 0 := by
  induction k with
  | zero =>
    rw [previous,Submodule.mem_bot] at hz
    exact hz
  | succ k ih =>
    apply ih _ (fun i hi => h i (by omega))
    rw [previous] at hz
    obtain ⟨x,hx,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    apply add_mem hx
    have e := h k (by omega)
    rw [map_add,s.earlier k x hx,zero_add,s.pivot,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,symbolKernel,mem_ker,comp_apply,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at e
    exact e

theorem injective (hk : previous J k = ⊤) : Function.Injective (s.collect k) := by
  apply ker_eq_bot.mp
  rw [ker_eq_bot']
  intro z h
  refine s.detects (k:=k) (by rw [hk];exact Submodule.mem_top) ?_
  intro i hi
  exact congrFun h ⟨i,hi⟩

theorem bijective [FiniteDimensional K Z] (hk : previous J k = ⊤) :
    Function.Bijective (s.collect k) := by
  have h : finrank K Z = finrank K (Rows J k) := by rw [rows_rank,hk,finrank_top]
  exact ⟨s.injective hk,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp
    (s.injective hk)⟩

variable (F : ∀ j, V →ₗ[K] Layer K j)

def reduced (k d : ℕ) : V →ₗ[K] Rows J k :=
  LinearMap.pi fun i => (s.row i.val).comp (collisionSeries F J (d+i.val))

theorem earlier_value (j i : ℕ) (hi : i < j) (x : V) :
    s.row j (collisionSeries F J i x) = 0 :=
  s.earlier j _ (previous_le J hi (mem_range_self (J i) (F i x)))

theorem central_apply (k : ℕ) (x : V) (i : Fin k) :
    s.reduced F k 0 x i = (symbolKernel J i.val).mkQ (F i.val x) := by
  change s.row i.val (collisionSeries F J (0+i.val) x) = _
  rw [zero_add]
  exact s.pivot _ _

theorem special (k : ℕ) (x : V) :
    x ∈ ker (s.reduced F k 0) ↔ ∀ j < k, F j x ∈ symbolKernel J j := by
  rw [mem_ker,funext_iff]
  simp only [s.central_apply,Pi.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h j hj => h ⟨j,hj⟩,fun h i => h i.val i.isLt⟩

theorem same_kernel (k : ℕ) :
    ker (s.reduced F k 0) = ker (normalizedSeries F J k 0) := by
  ext x
  rw [s.special,normalized_kernel]

theorem same_special (t : Split J) (k : ℕ) : s.reduced F k 0 = t.reduced F k 0 := by
  ext x i
  rw [s.central_apply,t.central_apply]

end Split

end
end EPI.Collision
