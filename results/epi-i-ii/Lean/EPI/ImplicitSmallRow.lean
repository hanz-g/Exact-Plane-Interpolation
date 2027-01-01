import EPI.ImplicitIncrement

/-! One row correction with the error measured in the product of ideals. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

variable {F : κ → Expression ι} {z z' : ι → A} {u₀ t : ι → K} {c : κ → A}

def Close (I : Ideal A) (x y : ι → A) := ∀ i, x i - y i ∈ I

theorem Close.chain {a b c : ι → A} (l : Close I a b) (k : Close I b c) :
    Close I a c := by
  intro i
  rw [← sub_add_sub_cancel (a i) (b i) (c i)]
  exact Ideal.add_mem _ (l i) (k i)

theorem Close.restrict {J : Ideal A} (k : Close I z z') (h : I ≤ J) :
    Close J z z' := fun i => h (k i)

theorem Close.residue (h : I ≤ RingHom.ker ρ) (k : Close I z z') (q : ρ ∘ z' = u₀) :
    ρ ∘ z = u₀ := by
  funext i
  have t := RingHom.mem_ker.mp (h (k i))
  rw [map_sub,sub_eq_zero] at t
  exact t.trans (congrFun q i)

theorem correct_row [DecidableEq κ] (p : ∀ y, ρ (s y) = y)
    (d : Function.Surjective (differential F u₀)) (h : I ≤ RingHom.ker ρ)
    (b : ρ ∘ z = u₀) (a : Close I c (run F 0 z))
    (i : κ) :
    ∃ z', Close I z' z ∧ Close I c (run F 0 z') ∧
      ∀ j, (j = i ∨ c j - run F 0 z j ∈ RingHom.ker ρ * I) →
        c j - run F 0 z' j ∈ RingHom.ker ρ * I := by
  obtain ⟨t,k⟩ := d (Pi.single i 1)
  let z' := perturb s z t (c i - run F 0 z i)
  have l (j) : run F 0 z' j - run F 0 z j - s ((Pi.single i 1 : κ → K) j) *
      (c i - run F 0 z i) ∈ RingHom.ker ρ * I := by
    have q := perturb_rule p h (a i) b F t j
    rwa [k] at q
  refine ⟨z',perturb_mem s (a i) z t,fun j => ?_,fun j g => ?_⟩
  · have w := Ideal.mul_le_right (l j)
    have q := Ideal.add_mem I w (Ideal.mul_mem_left I (s ((Pi.single i 1 : κ → K) j)) (a i))
    rw [sub_add_cancel] at q
    rw [← sub_sub_sub_cancel_right (c j) (run F 0 z' j) (run F 0 z j)]
    exact Ideal.sub_mem _ (a j) q
  by_cases r : j = i
  · subst j
    have q := l i
    rw [Pi.single_eq_same,map_one,one_mul,sub_sub_sub_cancel_right] at q
    rw [← neg_sub]
    exact Submodule.neg_mem _ q
  have q := l j
  rw [Pi.single_eq_of_ne r,map_zero,zero_mul,sub_zero] at q
  rw [← sub_sub_sub_cancel_right (c j) (run F 0 z' j) (run F 0 z j)]
  exact Ideal.sub_mem _ (g.resolve_left r) q

end
end EPI.Incidence.Implicit
