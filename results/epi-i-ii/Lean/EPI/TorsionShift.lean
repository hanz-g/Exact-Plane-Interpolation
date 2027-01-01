import EPI.TorsionNormalize

/-! Multiplication by a nonvanishing restricted section identifies the high twists. The strict drop at the two starting twists determines every higher kernel. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
    {U V : ℕ → Submodule K T} {x g y : T} {d n : ℕ}

structure Shift (U V : ℕ → Submodule K T) (g : T) (s : ℕ) : Prop where
  nonzero : g ≠ 0
  forward : ∀ r ∈ U s, g*r ∈ V s
  back : Covers U V g s

theorem Shift.from_dimension [IsDomain T] [Module.Finite K (U d)] [Module.Finite K (V d)]
    (e : g ≠ 0) (h : ∀ r ∈ U d, g*r ∈ V d)
    (w : finrank K (V d) ≤ finrank K (U d)) : Shift U V g d := by
  let M : U d →ₗ[K] V d :=
    ((LinearMap.mulLeft K g).domRestrict _).codRestrict _ fun r => h _ r.property
  have i : Function.Injective M := fun _ _ b => Subtype.ext (mul_left_cancel₀ e (congrArg Subtype.val b))
  have a : LinearMap.range M = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj i]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective i) w
  refine ⟨e,h,fun t q => ?_⟩
  obtain ⟨r,b⟩ := LinearMap.range_eq_top.mp a ⟨t,q⟩
  exact ⟨r.val,r.property,congrArg Subtype.val b⟩

theorem Strict.remains (h : Strict U x) (m : g ∈ U 0) (d : ℕ) : Remains U x d g :=
  ⟨h.mono (Nat.zero_le _) m,by simpa using h.power d m⟩

theorem Strict.origin (h : Strict U x) (m : Remains U x d g) : g ∈ U 0 :=
  h.lower_power m.1 (by rw [zero_add];exact m.2)

theorem Shift.remains (c : Shift U V g d) (h : Remains U x d y) :
    Remains V x d (g*y) :=
  ⟨c.forward _ h.1,by rw [mul_left_comm];exact c.forward _ h.2⟩

theorem Shift.reflect [IsDomain T] (c : Shift U V g d) (h : Remains V x d y) :
    ∃ r, Remains U x d r ∧ g*r = y := by
  obtain ⟨r,a,rfl⟩ := c.back _ h.1
  obtain ⟨s,b,t⟩ := c.back _ h.2
  rw [mul_left_comm] at t
  exact ⟨r,⟨a,(mul_left_cancel₀ c.nonzero t) ▸ b⟩,rfl⟩

theorem Shift.simple [IsDomain T] (c : Shift U V g d) (l : Strict U x)
    (z : ∀ r ∈ U 0, ∃ b : K, r = b • y) : Simple V x d (g*y) := by
  intro t e
  obtain ⟨r,h,rfl⟩ := c.reflect e
  obtain ⟨b,p⟩ := z _ (l.origin h)
  exact ⟨b,by rw [p,mul_smul_comm]⟩

end
end EPI.Incidence.Coble.Torsion
