import EPI.FastCurveArc

/-! Apply the one-point lifting calculation independently at the moving first point and at the nine remaining points. -/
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
variable {v₀ : Ten → Geometric K × Geometric K}
variable [CharZero K] [IsAlgClosed K]

theorem Setup.ends (u : Setup arc e F v' j' f f')
    (r : Shape a (k+m) δ S) (b : RowData arc j' p' k δ W W')
    (g : p' ∈ sections v' a) :
    Ends (point e) f W (2*(k+m)+δ) := by
  have h := u.marks 0
  rw [first_site] at h
  have l := (mem_sections.mp g).2 0
  rw [ordersOf,r.first,← b.value] at l
  apply moving_ends arc u.parameter h.1 h.2 u.specializes (node e u.equation)
    u.origin u.secant u.translate b.coeffs
  convert l using 2
  omega

theorem Setup.traces (u : Setup arc e F v' j' f f')
    (r : Shape a (k+m) δ S) (b : RowData arc j' p' k δ W W')
    (g : p' ∈ sections v' a) :
    ∃ Z : Fin (m+1) → R K, ∀ i, Trace (point e) S δ (k+i.val) (W i) (Z i) := by
  have h := (affine_sextic e u.equation).1
  have y (i) := trace_exists e (node e u.equation).vanishes r i
    ((degree_le (b.coeffs i)).trans (b.bounds i))
  refine Classical.axiomOfChoice (fun i => y i ?_)
  intro t l
  have z := (mem_sections.mp g).2 t
  rw [← b.value] at z
  exact local_orders arc u.parameter (u.marks t).1 (u.marks t).2 u.specializes
    (h.order t) (u.nodes t l) b.coeffs z i

theorem Setup.expose (u : Setup arc e F v' j' f f')
    (r : Shape a n δ S) (g : p' ∈ sections v' a)
    (h : Coeff π ((X 0)^δ * affine F ^ n) p') :
    Initial arc (point e) j' p' n δ := by
  have d : p'.totalDegree ≤ 6*n+δ := by
    have b := (mem_sections.mp g).1
    rw [r.degree] at b
    omega
  have c := start_weight arc j' h d
  exact initial_of_row e u.equation (affine_sextic e u.equation).1
    u.specializes u.degree u.parameter c h

end
end EPI.Incidence.Coble.FastCurve
