import EPIEllipticInverseScaling
import EPIEllipticUnadjustedRanks

/-! The finite Fourier coordinates are a linear equivalence on the full space of symmetric theta coefficient families. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

variable {c : ℤ → ℤ → K} {P R : Kˣ}

def solutions (n : ℕ) (h N : ℤ) (T R : Kˣ) : Submodule K (ℤ → ℤ → K) where
  carrier := {c | Automorphic n h N T R c}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => by simp⟩
  add_mem' := by
    intro c d g a
    change Automorphic n h N T R c at g
    change Automorphic n h N T R d at a
    exact ⟨fun v i w => by simp [g.parity v i w,a.parity v i w],
      fun v i => by simp [g.swap,a.swap],
      fun v i => by simp [g.translate,a.translate,mul_add]⟩
  smul_mem' := by
    intro x c g
    change Automorphic n h N T R c at g
    exact ⟨fun v i w => by simp [g.parity v i w],fun v i => by simp [g.swap],
      fun v i => by simp [g.translate]; ring⟩

def coordinates (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (T R P : Kˣ) :
    solutions n h N T R →ₗ[K] (Index n l → K) :=
  ((sample n N l).comp (scale n h N T P)).comp (solutions n h N T R).subtype

theorem bijective_coordinates (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (T R P : Kˣ) : Function.Bijective (coordinates n h N l T R P) := by
  constructor
  · intro x y t
    have a : Automorphic n h N T R x.val := x.property
    have e : Automorphic n h N T R y.val := y.property
    exact Subtype.ext (scale_injective n h N T P ((a.scaled p P).ext (e.scaled p P) b p m t))
  intro a
  obtain ⟨c,⟨x,y⟩,_⟩ := unique_expansion b p m (R*P^h) a
  have t : Automorphic n h N T R (scale n h N T⁻¹ P⁻¹ c) := by
    apply of_scaled (P:=P) _ p
    rw [scale_scale]
    exact x
  refine ⟨⟨_,t⟩,?_⟩
  change sample n N l (scale n h N T P (scale n h N T⁻¹ P⁻¹ c)) = a
  rw [scale_scale,y]

def fourierEquiv (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n) (T R P : Kˣ) :
    solutions n h N T R ≃ₗ[K] (Index n l → K) :=
  LinearEquiv.ofBijective _ (bijective_coordinates b p m T R P)

theorem dimension (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n) (T R : Kˣ) :
    (Module.finrank K (solutions n h N T R):ℤ) = amount n l := by
  rw [(fourierEquiv b p m T R 1).finrank_eq,Module.finrank_pi]
  exact index_card (fun i w => (b.positive i w).le)

end
end EPI.Elliptic
