import EPI.FastCurveShiftBounds

/-! Raise the weight of an integral expansion whose restrictions all vanish. Only the sextic itself must be irreducible. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}

structure RowData (arc : Arc π) (j' p' : R L) (k δ : ℕ)
    (W : Fin (m+1) → R K) (W' : Fin (m+1) → R L) : Prop where
  coeffs : ∀ i, Coeff π (W i) (W' i)
  bounds : Bounded k δ W'
  value : assemble j' arc.step W' = p'

theorem raise_weight [CharZero K] (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (j₀ : Actual (site (point e)) J (affine F))
    (h : Coeff π (affine F) j') (v : j'.totalDegree ≤ 6)
    (b : RowData arc j' p' (k+1) δ W W') (t : ∀ i, atNode (point e) (W i) = 0) :
    ∃ (Z : Fin (m+1+1) → R K) (Z' : Fin (m+1+1) → R L), RowData arc j' p' k δ Z Z' := by
  have u : (affine F).totalDegree = 6 := by have r : ((affine F).totalDegree:ℤ) = 6 := j₀.degree;omega
  have a (i : Fin (m+1)) := divide_both (d:=6*(k+i.val)+δ) arc h u v j₀.nz (b.coeffs i)
    (divisible e l (t i)) (by have := b.bounds i;omega)
  choose P P' Q Q' y z w r q using a
  have d : Bounded (k+1) δ Q' := by
    intro i
    have := r i
    omega
  exact ⟨_,_,next_coeff y z,next_bound w d,(next_value q).trans b.value⟩

theorem start_weight (arc : Arc π) (j' : R L) (g : Coeff π p p')
    (l : p'.totalDegree ≤ 6*k+δ) :
    RowData (m:=0) arc j' p' k δ (fun _ => p) (fun _ => p') := by
  refine ⟨fun _ => g,fun i => l.trans (by omega),?_⟩
  simp [assemble,eval_poly]

end
end EPI.Incidence.Coble.FastCurve
