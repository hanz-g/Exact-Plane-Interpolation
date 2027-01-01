import EPIPaperIThirdJetException

/-! The exceptional direction is necessary as well as sufficient. There is no generality condition on the first two coefficients. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

theorem plane_apply (f : Plane K →ₗ[K] V) (a : Plane K) :
    f a = a.1 • f (axis K) + a.2 • f (zeroAtQ K) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  simp [axis,zeroAtQ]

namespace Split
variable (d : Split K) (r : Triple K)

def ev : ker (projected d.A r) →ₗ[K] Plane K :=
  d.atQ.domRestrict _

theorem last : d.atQ (lift d.A r (zeroAtQ K)) = (0,d.obstruction r) := by
  refine Prod.ext rfl ?_
  change d.value (times r (d.A (zeroAtQ K))) = d.value (times (d.A (zeroAtQ K)) r)
  rw [times_comm]

theorem isomorphism : Function.Bijective (d.ev r) ↔ d.obstruction r ≠ 0 := by
  constructor
  · intro h e
    have g : d.ev r (graph d.A r (zeroAtQ K)) = d.ev r 0 := by
      rw [map_zero]
      exact (d.last r).trans (by rw [e]; rfl)
    have u : zeroAtQ K = 0 := (graph d.A r).injective ((h.1 g).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd u)
  intro h
  have i : Function.Injective (d.ev r) := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro v hv
    obtain ⟨a,rfl⟩ := (graph d.A r).surjective v
    have f : a.1 = 0 := congrArg Prod.fst hv
    change (d.atQ.comp (lift d.A r)) a = 0 at hv
    rw [plane_apply,f,zero_smul,zero_add,LinearMap.comp_apply,d.last] at hv
    have g : a.2 * d.obstruction r = 0 := congrArg Prod.snd hv
    have eq : a = 0 := Prod.ext f ((mul_eq_zero.mp g).resolve_right h)
    rw [eq,map_zero]
  have e : finrank K (ker (projected d.A r)) = finrank K (Plane K) := (graph d.A r).finrank_eq.symm
  exact ⟨i,(injective_iff_surjective_of_finrank_eq_finrank e).mp i⟩

theorem sharp (a b t : K) :
    Function.Bijective (d.ev (a,b,t)) ↔ t ≠ d.bad a b :=
  (d.isomorphism _).trans (not_congr (d.unique_bad a b t))

end Split

end
end EPI.MovingZero
