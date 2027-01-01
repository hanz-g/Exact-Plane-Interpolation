import EPI.ImplicitReflect

/-! Inverse function theorem on the full nilpotent neighborhood over a field, with the chosen residue point and a prescribed right-hand side. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

variable {F : κ → Expression ι} {z z' : ι → A} {u₀ t : ι → K} {c : κ → A}

variable [Finite ι] [Finite κ]

theorem artin_unique (p : ∀ y, ρ (s y) = y) (r : IsNilpotent (RingHom.ker ρ))
    (d : Function.Injective (differential F u₀)) (b : ρ ∘ z = u₀) (b' : ρ ∘ z' = u₀)
    (t : run F 0 z' = run F 0 z) : z' = z := by
  have a : Close (RingHom.ker ρ) z' z := by
    intro i
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact congrFun (b'.trans b.symm) i
  have k (n : ℕ) : Close (RingHom.ker ρ ^ n) z' z := by
    induction n with
    | zero => intro i;simp
    | succ n q =>
      cases n with
      | zero => rwa [pow_one]
      | succ n =>
        have v := linear_error p (Ideal.pow_le_self (by omega : n+1 ≠ 0)) b q F
        rw [t,sub_self] at v
        rw [pow_succ']
        intro i
        apply reflect s d (z:=z'-z)
        intro j
        have w := v j
        rwa [Pi.zero_apply,zero_sub,Submodule.neg_mem_iff] at w
  obtain ⟨n,h⟩ := r
  have m := k n
  rw [h] at m
  exact funext fun i => sub_eq_zero.mp (Ideal.mem_bot.mp (m i))

theorem artin_inverse (p : ∀ y, ρ (s y) = y) (r : IsNilpotent (RingHom.ker ρ))
    (d : Function.Bijective (differential F u₀)) (h : ρ ∘ c = run F 0 u₀) :
    ∃! z : ι → A, ρ ∘ z = u₀ ∧ run F 0 z = c := by
  have b : ρ ∘ (s ∘ u₀) = u₀ := funext fun _ => p _
  have l : Close (RingHom.ker ρ) c (run F 0 (s ∘ u₀)) := by
    have y := run_map ρ F 0 (s ∘ u₀)
    rw [b,map_zero,← h] at y
    intro i
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact congrFun y.symm i
  obtain ⟨z,t,k⟩ := artin_lift p r d.2 le_rfl b l
  have g := t.residue le_rfl b
  exact ⟨z,⟨g,k⟩,fun w a => artin_unique p r d.1 g a.1 (a.2.trans k.symm)⟩

end
end EPI.Incidence.Implicit
