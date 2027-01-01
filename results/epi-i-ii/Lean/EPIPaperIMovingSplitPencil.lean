import EPIPaperIMovingEvaluation

/-! For every good direction the pencil is already free of common zeros, by projection to the generated first summand. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

structure Fibres (X : Type*) (d : Split K) (Q : X) where
  E : X → Twist K →ₗ[K] Plane K
  marked : E Q = d.atQ
  first : ∀ x (v : Twist K), (E x v).1 = (E x (v.1,0)).1
  generates : ∀ x, ∃ a : Plane K, (E x (a,0)).1 ≠ 0
  finite : ∀ v w, wedge (E Q v) (E Q w) ≠ 0 →
    {x | wedge (E x v) (E x w) = 0}.Finite

namespace Fibres
variable {Q : X} {d : Split K} (F : Fibres X d Q)
include F

theorem generates_line (r : Triple K) (x : X) :
    F.E x (lift d.A r (axis K)) ≠ 0 ∨ F.E x (lift d.A r (zeroAtQ K)) ≠ 0 := by
  by_contra! h
  obtain ⟨a,ha⟩ := F.generates x
  have z := plane_apply ((F.E x).comp (lift d.A r)) a
  simp only [LinearMap.comp_apply,h.1,h.2,smul_zero,zero_add] at z
  exact ha ((F.first x (lift d.A r a)).symm.trans (congrArg Prod.fst z))

theorem general (r : Triple K) (h : d.obstruction r ≠ 0) :
    ∀ᶠ t : K in cofinite, Nowhere F.E (lift d.A r ((1,t) : Plane K)) := by
  have m := F.finite (lift d.A r (axis K)) (lift d.A r (zeroAtQ K))
    (by rw [F.marked,d.det];exact h)
  filter_upwards [pencil (F.generates_line r) m] with t ht
  rw [plane_apply (lift d.A r) (1,t),one_smul]
  exact ht

end Fibres

end
end EPI.MovingZero
