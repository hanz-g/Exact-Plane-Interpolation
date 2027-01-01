import EPI.FastSmoothNeighborhood
import EPI.FastSmoothAngle

/-! On an old exceptional divisor the first polar is a unit. At the new point the leading term is the strict transform of the old line. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}

theorem old_test (l : w₁ 0 = X 0) (a : markCoordinate p 0 ≠ 0)
    (u : j ∈ markedIdeal p ^ 2) (d : Nondeg (markCoordinate p) j)
    (r : ∀ i (z : Fin 2 → K), z 0 = 0 → eval z (strict p i 2 j) = 0 →
      SimpleFinite (fiberAt z (oldLayer p i w₁))) :
    OldTest p j w₁ := by
  intro i z h
  refine ⟨fun k => ?_,PlaneBlowup.node u d i h,fun q _ => old_cross l a u d h q,r i z h⟩
  exact a ((old_gradient l p i h).1.symm.trans (k.2 0))

theorem line_pull (i : Fin 2) : strict ((0:K),0) i 1 (X 0) = ray i (X 1) 0 := by
  have b : X (0 : Fin 2) ∈ markedIdeal ((0:K),0) ^ 1 :=
    mem_one.mpr (by rw [eval_X];rfl)
  have t := strict_factor i b
  rw [blow_X,show markCoordinate ((0:K),0) 0 = 0 from rfl,map_zero,add_zero,pow_one] at t
  exact (mul_left_cancel₀ (X_ne_zero _) t).symm

theorem simple_line (i : Fin 2) (w : Fin 2 → K) :
    ¬ Singular w (ray i (X 1) 0) := by
  intro h
  have t := h.2 1
  have k := h.1
  fin_cases i
  · simp [PlaneBlowup.ray] at k
  simp [PlaneBlowup.ray] at t

end
end EPI.Incidence.Coble.FastSmooth
