import EPI.FastSmoothHomogeneous
import EPI.FastSmoothLine

/-! The marked geometric generic solution, viewed through any normalizing valuation. All chart changes below use the same parameter, center and lists of coefficients. -/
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

structure Deformation (π : Place A K L) where
  e : FieldOfDefinition →+* K
  F : H 3 K
  w : Levels → R K
  r : Levels → R K
  g : Levels → R K
  v : Fin 2 → K
  h : L
  data : Data L
  valuation : Normalizes π
  equation : Equation (point e) F
  seed : Seed (point e) w r
  aligned : Aligned (point e) (direction v (affine F))
  center : Center (point e) (affine F) v w g
  nz : h ≠ 0
  bounded : Bounded data
  lifted : Lifted π (point e) (affine F) w data.sites (move h data.velocity)
    h data.sextic (Smoothing.secant h data.velocity data.sextic) data.layers data.aux
  initial : Smoothing.Specializes π (base (point e) (affine F) v w g) data

namespace Deformation
variable (t₁ : Deformation π)

def marks := Function.update t₁.data.sites 0 (move t₁.h t₁.data.velocity)

def fastCurve := assemble t₁.data.sextic t₁.h t₁.data.layers

theorem on_sheets (l : At π P P') : DataAt π P P' t₁.F (ValuedArc.form 6 t₁.data.sextic)
    (sheets t₁.w) (sheets t₁.data.layers) := by
  refine ⟨l,?_,sheet_link t₁.lifted.plane⟩
  have p := (of_coeff t₁.lifted.special).forms 6
  rwa [recover_form t₁.equation.degree] at p

theorem homogeneous :
    ValuedArc.form 67 t₁.fastCurve =
      stack (ValuedArc.form 6 t₁.data.sextic) t₁.h (sheets t₁.data.layers) :=
  form_stack t₁.bounded.degree _ t₁.bounded.layers

theorem mark_limit [CharZero K] [IsAlgClosed K] (l : At π P P') (p : P ≠ 0)
    (q : Singular P' (ValuedArc.form 67 t₁.fastCurve)) :
    OnMark (point t₁.e) P := by
  by_contra k
  rw [t₁.homogeneous] at q
  exact (ordinary_regular t₁.e t₁.seed t₁.equation k p).smooth
    (t₁.on_sheets l) t₁.valuation t₁.nz t₁.lifted.parameter (by decide) q

end Deformation

end
end EPI.Incidence.Coble.FastSmooth
