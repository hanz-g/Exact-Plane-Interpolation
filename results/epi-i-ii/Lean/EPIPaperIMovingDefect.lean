import EPIPaperIMovingLift

/-! The limit needs only an upper bound on its kernel. Defects of the two jet tests enter additively. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

namespace Motion
variable (F : Motion K W H J k) (p : V →ₗ[K] H)

def firstProjection : ker (F.system p 0) →ₗ[K] W :=
  (fst K W V).domRestrict _

def bottom : W →ₗ[K] H × (Fin k → K) := (F.proj 0).prod (F.head 0)

theorem constraints (x : ker (F.system p 0)) :
    F.bottom x.val.1 = 0 ∧ F.tail 0 x.val.1 + F.low (p x.val.2) = 0 := by
  obtain ⟨⟨w,v⟩,h⟩ := x
  rw [LinearMap.mem_ker,apply_system,mid_zero,zero_pow (Nat.succ_ne_zero k),zero_smul,
    add_zero,add_zero] at h
  change (F.proj 0 w,F.head 0 w) = 0 ∧ F.tail 0 w + F.low (p v) = 0
  simpa only [Prod.mk_eq_zero,and_assoc] using h

variable [FiniteDimensional K V]

theorem zero_kernel :
    finrank K (ker (F.firstProjection p)) ≤ finrank K (ker (F.low.comp p)) := by
  let T := ker (F.firstProjection p)
  have b (x : T) : F.second p 0 x.val ∈ ker (F.low.comp p) := by
    have eq : x.val.val.1 = 0 := LinearMap.mem_ker.mp x.property
    have z := (F.constraints p x.val).2
    rw [eq,map_zero,zero_add] at z
    exact LinearMap.mem_ker.mpr z
  let u := ((F.second p 0).domRestrict T).codRestrict (ker (F.low.comp p)) b
  have j : Function.Injective u := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((LinearMap.mem_ker.mp x.property).trans
      (LinearMap.mem_ker.mp y.property).symm) (congrArg Subtype.val eq)
  exact LinearMap.finrank_le_finrank_of_injective j

variable [FiniteDimensional K W]

theorem at_zero :
    finrank K (ker (F.system p 0)) ≤
      finrank K (ker F.bottom) + finrank K (ker (F.low.comp p)) := by
  have a : range (F.firstProjection p) ≤ ker F.bottom := by
    rintro _ ⟨w,rfl⟩
    exact LinearMap.mem_ker.mpr (F.constraints p w).1
  rw [← (F.firstProjection p).finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono a) (F.zero_kernel p)

theorem moving_bound : ∀ᶠ t in cofinite,
    finrank K (ker (F.proj t)) + finrank K (ker ((range (F.proj t)).mkQ.comp p)) ≤
      finrank K (ker F.bottom) + finrank K (ker (F.low.comp p)) := by
  filter_upwards [generic_ker_bound (F.system p) (F.path p),eventually_cofinite_ne 0]
    with t g h
  refine le_trans ?_ (g.trans (F.at_zero p))
  rw [← (F.second p t).finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono (F.covers p t)) (F.projection p h)

end Motion

end
end EPI.MovingZero
