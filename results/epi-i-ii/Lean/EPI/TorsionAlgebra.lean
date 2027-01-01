import EPI.TorsionCokernel

/-! Compatible pairs of functions and the induced relation on test images. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {T B : Type*} [CommRing T] [Algebra K T]
    [CommRing B] [Algebra L B]

structure RingLink (p : Place S K L) (T B : Type*) [CommRing T] [Algebra K T]
    [CommRing B] [Algebra L B] extends Link p T B where
  one : rel 1 1
  mul : ∀ ⦃x y u v⦄, rel x u → rel y v → rel (x*y) (u*v)


variable {R : RingLink p T B} {U V : ℕ → Submodule K T} {A C : ℕ → Submodule L B}
    {x g y : T} {u v w : B} {d n : ℕ}

theorem RingLink.pow (R : RingLink p T B) (z : R.rel x u) (d : ℕ) : R.rel (x^d) (u^d) := by
  induction d with
  | zero => rw [pow_zero,pow_zero];exact R.one
  | succ d ih => rw [pow_succ,pow_succ];exact R.mul ih z

theorem RingLink.scale (R : RingLink p T B) (z : R.rel x u) (n : ℕ) :
    R.rel (n • x) (n • u) := by
  simpa only [Nat.cast_smul_eq_nsmul] using R.smul (Related.nat p n) z

theorem RingLink.derivative (R : RingLink p T B) (z : R.rel x u) (w : R.rel y v) (n : ℕ) :
    R.rel (derivativeSum n x y) (derivativeSum n u v) :=
  R.toLink.sum _ (fun i _ => R.mul (R.pow z i) (R.pow w (n-i)))

theorem RingLink.zero_special (h : R.toLink.Reflects (U d) (A d)) (t : y ∈ U d)
    (l : R.rel y 0) : y = 0 := by
  by_contra z
  let f : Unit → T := fun _ => y
  let g' : Unit → B := fun _ => 0
  have i : LinearIndependent K f := Fintype.linearIndependent_iff.mpr (by
    intro c e j
    simp [f] at e
    exact e.resolve_right z)
  have u := h.independent (x:=f) (y:=g') (fun _ => t) (fun _ => (A d).zero_mem)
    (fun _ => l) i
  exact u.ne_zero () rfl

theorem RingLink.lift_image (z : R.rel x u) (l : R.toLink.Lifts (U d) (A d)) :
    R.toLink.Lifts (image U x d) (image A u d) := by
  intro e t
  obtain ⟨r,a,s,b,rfl⟩ := mem_image.mp t
  obtain ⟨r',i,j⟩ := l _ a
  obtain ⟨s',k,m⟩ := l _ b
  exact ⟨_,mem_image.mpr ⟨r',i,s',k,rfl⟩,R.sub (R.mul (R.pow z d) j) m⟩

theorem RingLink.rank_le (z : R.rel x u) (l : R.toLink.Lifts (U d) (A d))
    (j : R.toLink.Reflects (U (d+d)) (A (d+d))) (h : Bounded U x d) (t : Bounded A u d)
    [Module.Finite K (U d)] [Module.Finite L (A d)] :
    finrank K (image U x d) ≤ finrank L (image A u d) := by
  obtain ⟨r,a,e⟩ := list_basis (image U x d)
  choose s b w using fun i => lift_image z l _ (a i)
  exact list_rank b (j.independent (fun i => h (a i)) (fun i => t (b i)) w e)

end
end EPI.Incidence.Coble.Torsion
