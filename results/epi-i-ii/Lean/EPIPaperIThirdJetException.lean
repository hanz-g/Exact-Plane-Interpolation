import EPIPaperIProjectedTriple

/-! In the affine chart of directions the bad locus is a hyperplane. Its coefficient in the last jet is nonzero. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

def axis (K : Type*) [Field K] : Plane K := (1,0)
def zeroAtQ (K : Type*) [Field K] : Plane K := (0,1)

structure Split (K : Type*) [Field K] where
  A : Plane K →ₗ[K] Triple K
  value : Triple K →ₗ[K] K
  unit : (A (zeroAtQ K)).1 ≠ 0
  separates : ∀ b, value b = 0 → b.1 = 0 → b.2.1 = 0 → b = 0

namespace Split
variable (d : Split K)

def atQ : Twist K →ₗ[K] Plane K :=
  ((fst K K K).comp (fst K _ _)).prod (d.value.comp (snd K _ _))

def obstruction : Triple K →ₗ[K] K := d.value.comp (times (d.A (zeroAtQ K)))

theorem times_comm (a r : Triple K) : times a r = times r a := by
  ext <;> simp [times] <;> ring

theorem det (r : Triple K) :
    wedge (d.atQ (lift d.A r (axis K))) (d.atQ (lift d.A r (zeroAtQ K))) =
    d.obstruction r := by
  change 1 * d.value (times r (d.A (zeroAtQ K))) - _ * 0 =
    d.value (times (d.A (zeroAtQ K)) r)
  rw [one_mul,mul_zero,sub_zero,times_comm]

theorem slope : d.obstruction (0,0,1) ≠ 0 := by
  intro h
  have g : d.value (0,0,(d.A (zeroAtQ K)).1) = 0 := by
    simpa [obstruction,times] using h
  have y := d.separates _ g rfl rfl
  exact d.unit (congrArg (fun b : Triple K => b.2.2) y)

def bad (a b : K) : K := - d.obstruction (a,b,0) / d.obstruction (0,0,1)

theorem unique_bad (a b t : K) : d.obstruction (a,b,t) = 0 ↔ t = d.bad a b := by
  have decomp : (a,b,t) = (a,b,(0:K)) + t • ((0,0,1) : Triple K) := by simp
  rw [decomp,map_add,map_smul,smul_eq_mul,bad,eq_div_iff d.slope,add_comm,add_eq_zero_iff_eq_neg]
end Split

end
end EPI.MovingZero
