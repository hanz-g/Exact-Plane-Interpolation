import EPI.TorsionAlgebra

/-! A diagram of two square tests. The larger rank can only occur on the generic side. If the special test has nullity one and the generic test is singular, the cokernel also specializes. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {T B : Type*} [CommRing T] [Algebra K T]
    [CommRing B] [Algebra L B]

variable {R : RingLink p T B} {U V : ℕ → Submodule K T} {A C : ℕ → Submodule L B}
    {x g y : T} {u v w : B} {d n : ℕ}

structure Compatible (R : RingLink p T B)
    (U : ℕ → Submodule K T) (A : ℕ → Submodule L B) (x : T) (u : B) (d : ℕ) : Prop where
  coordinate : R.rel x u
  left : Bounded U x d
  right : Bounded A u d
  square : Square U d
  agree : finrank L (A d) = finrank K (U d)
  target : finrank L (A (d+d)) = finrank K (U (d+d))
  lift : R.toLink.Lifts (U d) (A d)
  lift₂ : R.toLink.Lifts (U (d+d)) (A (d+d))
  reflect : R.toLink.Reflects (U d) (A d)
  reflect₂ : R.toLink.Reflects (U (d+d)) (A (d+d))

variable [Module.Finite K (U d)] [Module.Finite L (A d)]

theorem Compatible.no_defect (q : Compatible R U A x u d)
    (s : Simple U x d 0) : ¬ Defect A u d := by
  intro e
  have a := R.rank_le q.coordinate q.lift q.reflect₂ q.left q.right
  rw [zero_simple s] at a
  have t := e.low
  rw [q.agree] at t
  omega

theorem Compatible.outside (q : Compatible R U A x u d)
    (s : Simple U x d g) (m : Remains U x d g) (e : g ≠ 0) (t : Defect A u d)
    (l : y ∈ U (d+d)) (o : ¬ Hit U x d y) (r : R.rel y w) : ¬ Hit A u d w := by
  intro z
  have a : finrank L (image A u d) ≤ finrank K (image U x d) := by
    have j := t.low
    rw [q.agree] at j
    have := s.rank m e
    omega
  exact o (mem_image.mp <| Link.Reflects.reflect q.reflect₂ q.left q.right
    (R.lift_image q.coordinate q.lift) a l r (mem_image.mpr z))

omit [Module.Finite K (U d)] [Module.Finite L (A d)] in
theorem Compatible.error_mem (q : Compatible R U A x u d) {r s : B}
    (t : r ∈ A d) (m : s ∈ A d) : u^d*r-s ∈ A (d+d) :=
  q.right (mem_image.mpr ⟨r,t,s,m,rfl⟩)

end
end EPI.Incidence.Coble.Torsion
