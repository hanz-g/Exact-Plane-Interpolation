import EPI.FastCurveWeight

/-! For a normalized limit X^δ j^n, stop at the first nonzero tuple of traces. The leading term is forced if weight n is attained. -/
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

theorem RowData.leading (u : RowData arc j' p' 0 δ W W')
    (h : Coeff π j j') (z : j ≠ 0) (zero : Related π 0 arc.step)
    (v : Coeff π ((X 0)^δ * j^m) p') : W 0 = (X 0)^δ := by
  have d := assemble_coeff h u.coeffs zero
  rw [assemble_zero,u.value] at d
  apply mul_right_cancel₀ (pow_ne_zero m z)
  ext i
  exact (d i).unique (v i)

theorem x_trace (x : Point K) (δ : ℕ) (o : Marked.Open x) :
    atNode x ((X 0)^δ) ≠ 0 := by
  rw [map_pow,atNode_X]
  apply pow_ne_zero
  apply div_ne_zero _ (inc_ne (chart_ne _))
  apply inc_ne
  change V x 1 ≠ 0
  rw [factor_y]
  apply mul_ne_zero
  · exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  intro s
  have b : x 4 ≠ 0 := o.top
  apply b
  have a := congrArg (Bridge.atPair 1 0) s
  simpa [Image.U] using a

def Initial (arc : Arc π) (x : Point K) (j' p' : R L) (n δ : ℕ) : Prop :=
  ∃ k m, k + m = n ∧ ∃ (W : Fin (m+1) → R K) (W' : Fin (m+1) → R L),
    RowData arc j' p' k δ W W' ∧ ∃ i, atNode x (W i) ≠ 0

theorem initial_of_row [CharZero K] (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (j₀ : Actual (site (point e)) J (affine F))
    (h : Coeff π (affine F) j') (v : j'.totalDegree ≤ 6)
    (zero : Related π 0 arc.step) (b : RowData arc j' p' k δ W W')
    (r : Coeff π ((X 0)^δ * affine F ^ (k+m)) p') :
    Initial arc (point e) j' p' (k+m) δ := by
  induction k generalizing m with
  | zero =>
    rw [zero_add] at r ⊢
    exact ⟨0,m,zero_add _,_,_,b,0,by rw [b.leading h j₀.nz zero r];exact x_trace _ _ (opens e)⟩
  | succ k ih =>
    by_cases z : ∀ i, atNode (point e) (W i) = 0
    · obtain ⟨Z,Z',a⟩ := raise_weight e l j₀ h v b z
      rw [show k+1+m = k+(m+1) by omega] at r ⊢
      exact ih a r
    push Not at z
    exact ⟨_,_,rfl,W,W',b,z⟩

end
end EPI.Incidence.Coble.FastCurve
