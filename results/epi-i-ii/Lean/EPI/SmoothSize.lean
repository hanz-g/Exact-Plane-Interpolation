import EPI.SmoothUniversal

/-! Exact counts for the finite smoothing presentation, including the short auxiliary polynomials and all global jet conditions. -/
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


def inputParts : Input ≃
    (Fin 9 × Fin 2) ⊕ Column 7 ⊕ Fin 2 ⊕ Unit ⊕ Row sizesW ⊕ Row trims where
  toFun
    | .site i k => .inl (i,k)
    | .sextic j => .inr (.inl j)
    | .velocity i => .inr (.inr (.inl i))
    | .constant => .inr (.inr (.inr (.inl ())))
    | .layer j => .inr (.inr (.inr (.inr (.inl j))))
    | .auxiliary j => .inr (.inr (.inr (.inr (.inr j))))
  invFun := Sum.elim (fun p => .site p.1 p.2) (Sum.elim Input.sextic
    (Sum.elim Input.velocity (Sum.elim (fun _ => .constant) (Sum.elim Input.layer Input.auxiliary))))
  left_inv i := by cases i <;> rfl
  right_inv := by rintro (i|i|i|i|i|i) <;> rfl

theorem number_inputs : Fintype.card Input = 11126 := by
  rw [Fintype.card_congr inputParts]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    card_column,card_row]
  decide +kernel

theorem piece_count : Fintype.card (Σ i : Fin 11, PieceRows i) = 8514 := by
  rw [Fintype.card_sigma]
  simp only [PieceRows,card_row]
  decide +kernel

theorem number_old : Fintype.card Old = 8544 := by
  rw [Fintype.card_sum,piece_count,card_row,Normal.j_rows]

theorem number_outputs : Fintype.card Output = 9766 := by
  rw [Fintype.card_sum,number_old,card_row]
  decide +kernel

end
end EPI.Incidence.Coble.Smoothing
