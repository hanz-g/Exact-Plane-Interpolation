import EPI.MarkedGermSmooth

/-! Taylor's estimate over an arbitrary augmented coefficient ring. Change one input at a time, without factorials or a characteristic assumption. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

variable {F : κ → Expression ι} {z z' : ι → A} {u₀ t : ι → K} {c : κ → A}

theorem sub_difference {x y z : ι → A} {a b c : κ → A}
    (M : (ι → A) →ₗ[A] (κ → A))
    (h : Close I (a-b) (M (x-y))) (k : Close I (b-c) (M (y-z))) :
    Close I (a-c) (M (x-z)) := by
  rw [← sub_add_sub_cancel x y z,map_add,← sub_add_sub_cancel a b c]
  intro i
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact Ideal.add_mem _ (h i) (k i)

theorem linear_perturb (s : K →+* A) (F : κ → Expression ι) (u t : ι → K)
    (z : ι → A) (w : A) :
    linearPart F 0 (s ∘ u) (perturb s z t w - z) = w • (s ∘ differential F u t) := by
  have l : perturb s z t w - z = w • (s ∘ t) := by
    funext i
    simp [perturb,mul_comm]
  rw [l,map_smul,← linearPart_zero,linearPart_map,map_zero]

theorem linear_error [Finite ι] (p : ∀ y, ρ (s y) = y)
    (h : I ≤ RingHom.ker ρ) (b : ρ ∘ z = u₀) (a : Close I z' z) (F : κ → Expression ι) :
    Close (RingHom.ker ρ * I) (run F 0 z' - run F 0 z)
      (linearPart F 0 (s ∘ u₀) (z'-z)) := by
  classical
  let := Fintype.ofFinite ι
  let lift := fun (S : Finset ι) i => if i ∈ S then z' i else z i
  have l (S : Finset ι) : Close I (lift S) z := by
    intro i
    dsimp [lift]
    split
    · exact a i
    simp
  have w (S : Finset ι) :
      Close (RingHom.ker ρ * I) (run F 0 (lift S) - run F 0 z)
        (linearPart F 0 (s ∘ u₀) (lift S-z)) := by
    induction S using Finset.induction_on with
    | empty => simp [lift,Close]
    | @insert i S e t =>
      apply sub_difference _ _ t
      have y : lift (insert i S) = perturb s (lift S) (Pi.single i 1) (z' i - z i) := by
        funext j
        by_cases k : j = i
        · subst j
          simp [lift,perturb,e]
        simp [lift,perturb,k]
      rw [y,linear_perturb]
      intro j
      rw [Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_comm (z' i - z i)]
      exact perturb_rule p h (a i) ((l S).residue h b) F (Pi.single i 1) j
  simpa [lift] using w Finset.univ

end
end EPI.Incidence.Implicit
