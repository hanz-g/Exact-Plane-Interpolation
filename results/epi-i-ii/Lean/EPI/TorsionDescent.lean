import EPI.TorsionPower

/-! Finite-dimensional descent of the corank-one condition from a positive tensor power. There is no assumption of smoothness, completeness or formal effectivity. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {T B : Type*} [CommRing T] [Algebra K T]
    [CommRing B] [Algebra L B]

variable {R : RingLink p T B} {U V : ℕ → Submodule K T} {A C : ℕ → Submodule L B}
    {x g y : T} {u v w : B} {d n : ℕ}

theorem Compatible.even [IsDomain T] [CharZero K]
    [Module.Finite K (U d)] [Module.Finite K (U (d+d))] [Module.Finite L (A (d+d))]
    [Module.Finite K (V ((n+1)*d))] [Module.Finite L (C ((n+1)*d))]
    (q : Compatible R U A x u d) (h : Strict U x)
    (e : g ∈ U 0) (p : g ≠ 0) (z : ∀ r ∈ U 0, ∃ a : K, r = a • g)
    (j : Compatible R V C x u ((n+1)*d))
    (t : Shift U V (g^n) ((n+1)*d)) (t' : Shift U V (g^n) ((n+1)*d+(n+1)*d))
    (m : ∀ a ∈ A d, a^(n+1) ∈ C ((n+1)*d)) (f : Defect C u ((n+1)*d)) :
    Defect A u d := by
  have s : Simple U x d g := fun _ l => z _ (h.origin l)
  have a := h.remains e d
  obtain ⟨y,l,o⟩ := Torsion.outside q.square (show Defect U x d from ⟨g,a,p⟩)
  obtain ⟨w,b,Y⟩ := q.lift₂ _ l
  obtain ⟨r,i,v,k,c,P,Q,E⟩ := q.normalize s a p l o b Y
  by_cases y₀ : c = 0
  · rw [y₀,zero_smul,sub_eq_zero] at E
    refine ⟨r,⟨i,by rw [E];exact k⟩,fun i' => p ?_⟩
    rw [i'] at P
    exact RingLink.zero_special q.reflect a.1 P
  have j' := j.outside (t.simple h z) (t.remains (h.remains e _))
    (mul_ne_zero t.nonzero p) f (h.obstruction_mem l t') (h.obstruction_derivative l o t p)
    (RingLink.power_lift q.coordinate P Q Y n)
  exact (j' (power_hit E y₀ (m _ i) (m _ k))).elim

theorem Compatible.odd [IsDomain T] [Module.Finite K (V d)] [Module.Finite L (C d)]
    (q : Compatible R V C x u d) (h : Strict U x) (e : ∀ r ∈ U 0, r = 0)
    (t : Shift U V g d) : ¬ Defect C u d := by
  apply q.no_defect
  intro y r
  obtain ⟨a,l,rfl⟩ := t.reflect r
  exact ⟨0,by rw [e a (h.origin l),mul_zero,zero_smul]⟩

end
end EPI.Incidence.Coble.Torsion
