import EPI.RigidityCoker

/-! The fast section is unique up to scaling on the very same geometric generic fiber. Its original 2355-row evaluation matrix has a 10-dimensional cokernel. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}
variable {q₀ : LocalData K}

variable [CharZero K] [IsAlgClosed K]

theorem upper (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F)))
    (b : Center (point e) (affine F) u w g)
    (q : Function.Injective σ)
    (t : Solution (base (point e) (affine F) u w g) y) :
    finrank L (Coker (marks σ y) fast) ≤ 10 := by
  have k := t.lifted b q
  have u' := cokernel (s:=generic σ y) k.first k.sextic (step_ne q)
  have d := defect_bound (s:=base (point e) (affine F) u w g) e l rfl rfl a q t b.bound
  exact u'.trans d

theorem one (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F)))
    (b : Center (point e) (affine F) u w g) (q : Function.Injective σ)
    (t : Solution (base (point e) (affine F) u w g) y) :
    h0 (marks σ y) fast = 1 ∧ finrank L (Coker (marks σ y) fast) = 10 := by
  have h := upper e l a b q t
  have r := fast_index (marks σ y)
  obtain ⟨m,d⟩ := t.fast_section b q
  have z := (affine_sextic e l).1.nz
  have p : Effective (marks σ y) fast :=
    ⟨by decide,_,m,d.ne (mul_ne_zero (X_ne_zero _) (pow_ne_zero _ z))⟩
  have k := h0_positive.mpr p
  omega

end
end EPI.Incidence.Coble.Rigidity
