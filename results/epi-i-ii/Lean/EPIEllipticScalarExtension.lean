import EPIEllipticTateMatrix

/-! Extend the limiting determinant to any coefficient field. Signs can be chosen after extending. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}
variable {d j : ℕ}

variable {S : Type*} [Field S]

theorem mode_map (f : K →+* S) (r : Index n l) (N : ℤ) (ξ : K) (d : ℕ) (v : ℤ) :
    f (mode N l ξ r d v) = mode N l (f ξ) r d v := by
  simp [mode,apply_ite f,jet_map]

theorem limiting_map (b : Balanced n h l) (f : K →+* S) (N : ℤ) (Λ ξ : K) :
    f.mapMatrix (limiting n N l Λ ξ) = limiting n N l (f Λ) (f ξ) := by
  ext r c
  change f (limiting n N l Λ ξ r c) = _
  simp only [limiting_entries b,map_add,apply_ite f,map_mul,map_inv₀,mode_map,map_zero]

theorem limiting_extend (b : Balanced n h l) (f : K →+* S)
    (a : (limiting n N l Λ ξ).det ≠ 0) :
    (limiting n N l (f Λ) (f ξ)).det ≠ 0 := by
  rw [← limiting_map b f,← RingHom.map_det]
  exact (map_ne_zero_iff f f.injective).mpr a

theorem square_lift (f : K →+* S) {A : S} {a : K} (g : A^2 = f a ^ 2) :
    ∃ v : K, v^2 = a^2 ∧ f v = A := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with rfl|rfl
  · exact ⟨a,rfl,rfl⟩
  exact ⟨-a,neg_sq _,map_neg f _⟩

end
end EPI.Elliptic
