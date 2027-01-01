import EPI.SmoothTests

/-! Exact conversion between the local polynomial rows, the central fixed map, and the moving family with a nonzero or zero parameter. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


theorem rows_eq (s : Data K) (a : K) :
    s.rows a = Seam.row s.sextic (secant a s.velocity s.sextic) (move a s.velocity)
      a s.layers s.aux := by
  have b : s.transported a = shift (move a s.velocity) ∘ s.layers :=
    funext fun i => atPoint_eq (move a s.velocity) (s.layers i)
  funext i
  rw [Data.rows,b]
  rfl

theorem transported_zero (b : Data A) : b.transported 0 = b.layers := by
  funext i
  rw [Data.transported,Function.comp_apply,move_coord,
    show (fun i => 0 * b.velocity i) = (0 : Fin 2 → A) by funext i; exact zero_mul _,atPoint_zero]

theorem rows_zero (b : Data A) (i) :
    b.rows 0 i = translated (secant 0 b.velocity b.sextic) b.layers i -
      b.sextic * b.aux i := by
  rw [Data.rows,transported_zero,adjustment,map_zero,zero_mul,zero_sub,sub_eq_add_neg]

theorem center_rows (s : Data K) :
    s.rows 0 = fixedRows s.sextic (direction s.velocity s.sextic) s.layers s.aux := by
  funext i
  rw [rows_zero,secant_zero]
  rfl

theorem near_zero (k : Bounded s) (a : K) :
    s.near a = 0 ↔ Family s.sextic (secant a s.velocity s.sextic) (move a s.velocity)
      a s.layers s.aux := by
  rw [Data.near,extract_zero,rows_eq]
  exact ⟨fun u => ⟨k.aux,u⟩,fun t => t.equations⟩

theorem total_zero (b : Data A) (h : A) :
    b.total h = 0 ↔ b.old = 0 ∧ b.near h = 0 := by
  constructor
  · intro l
    exact ⟨funext fun i => congrFun l (.inl i),funext fun i => congrFun l (.inr i)⟩
  rintro ⟨l,r⟩
  funext i
  cases i with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

theorem center (k : Bounded s) :
    s.total 0 = 0 ↔ s.old = 0 ∧ Jets s.sextic (direction s.velocity s.sextic) s.layers s.aux := by
  rw [total_zero,near_zero k,secant_zero,show move 0 s.velocity = (0,0) by simp [move],at_center]

end
end EPI.Incidence.Coble.Smoothing
