import EPI.ImplicitSmallRow

/-! An infinitesimal lifting theorem over any split augmented ring with nilpotent augmentation ideal, relative to every smaller ideal. No finiteness is assumed on the input coordinates or the ring. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

variable {F : κ → Expression ι} {z z' : ι → A} {u₀ t : ι → K} {c : κ → A}

variable [Finite κ]

theorem improve_all (p : ∀ y, ρ (s y) = y)
    (d : Function.Surjective (differential F u₀)) (h : I ≤ RingHom.ker ρ)
    (b : ρ ∘ z = u₀) (a : Close I c (run F 0 z)) :
    ∃ z', Close I z' z ∧ Close (RingHom.ker ρ * I) c (run F 0 z') := by
  classical
  let := Fintype.ofFinite κ
  have q (S : Finset κ) : ∃ z', Close I z' z ∧ Close I c (run F 0 z') ∧
      ∀ j ∈ S, c j - run F 0 z' j ∈ RingHom.ker ρ * I := by
    induction S using Finset.induction_on with
    | empty => exact ⟨z,fun i => by simp,a,by simp⟩
    | @insert i S _ u =>
      obtain ⟨z',k,l,t⟩ := u
      obtain ⟨y,r,e,g⟩ := correct_row p d h (k.residue h b) l i
      exact ⟨y,r.chain k,e,fun j w => g j ((Finset.mem_insert.mp w).imp_right (t j))⟩
  obtain ⟨z',k,_,t⟩ := q Finset.univ
  exact ⟨z',k,fun j => t j (Finset.mem_univ j)⟩

theorem nilpotent_lift (p : ∀ y, ρ (s y) = y)
    (d : Function.Surjective (differential F u₀)) (h : I ≤ RingHom.ker ρ)
    (b : ρ ∘ z = u₀) (a : Close I c (run F 0 z))
    {n : ℕ} (t : (RingHom.ker ρ)^n * I = ⊥) :
    ∃ z', Close I z' z ∧ run F 0 z' = c := by
  induction n generalizing z I with
  | zero =>
    rw [pow_zero,one_mul] at t
    subst I
    refine ⟨z,fun i => by simp,funext fun i => ?_⟩
    exact (sub_eq_zero.mp (Ideal.mem_bot.mp (a i))).symm
  | succ n k =>
    obtain ⟨y,l,q⟩ := improve_all p d h b a
    rw [pow_succ,mul_assoc] at t
    obtain ⟨w,u,r⟩ := k Ideal.mul_le_left (l.residue h b) q t
    exact ⟨w,(u.restrict Ideal.mul_le_right).chain l,r⟩

theorem artin_lift (p : ∀ y, ρ (s y) = y) (r : IsNilpotent (RingHom.ker ρ))
    (d : Function.Surjective (differential F u₀)) (h : I ≤ RingHom.ker ρ)
    (b : ρ ∘ z = u₀) (a : Close I c (run F 0 z)) :
    ∃ z', Close I z' z ∧ run F 0 z' = c := by
  obtain ⟨n,k⟩ := r
  exact nilpotent_lift p d h b a (n:=n) (by rw [k,zero_mul];rfl)

end
end EPI.Incidence.Implicit
