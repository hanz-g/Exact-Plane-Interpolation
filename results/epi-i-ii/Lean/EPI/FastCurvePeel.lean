import EPI.FastCurveOrderLift

/-! Division by the arc parameter and removal of the first term of an integral expansion. -/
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
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

theorem step_div (arc : Arc π) (h : Coeff π 0 f') :
    ∃ f g, Coeff π f g ∧ f' = C arc.step * g := by
  obtain ⟨f,a⟩ := developed arc h
  refine ⟨f,arc.step⁻¹ • f',?_,?_⟩
  · intro i
    have r := a.expand i
    rw [AddMonoidAlgebra.coeff_zero] at r
    exact r.slope
  rw [← MvPolynomial.smul_eq_C_mul,smul_inv_smul₀ arc.nonzero]

theorem step_order (arc : Arc π) (l : C arc.step * f' ∈ markedIdeal p₁ ^ n) :
    f' ∈ markedIdeal p₁ ^ n := by
  have k := Ideal.mul_mem_left _ (C arc.step⁻¹) l
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ arc.nonzero,map_one,one_mul] at k

theorem power_order (t : ExactOrder p₀ j 2) (n : ℕ) :
    ExactOrder p₀ (j^n) (2*n) := by
  induction n with
  | zero => rw [pow_zero,mul_zero];exact unit_order _ isUnit_one
  | succ n ih => rw [pow_succ,Nat.mul_succ];exact ih.mul t

def rest (Z : Fin (m+1+1) → A) (i : Fin (m+1)) := Z i.succ

theorem pop (j : R K) (c : K) (Z : Fin (m+1+1) → R K) :
    assemble j c Z = Z 0 * j^(m+1) + C c * assemble j c (rest Z) := by
  rw [assemble,assemble,eval_poly,eval_poly,Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,Fin.rev_zero,Fin.val_last,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  have l : i.succ.rev.val = i.rev.val := by
    have l₀ := BiranII.rev_total i
    have := BiranII.rev_total i.succ
    rw [Fin.val_succ] at this
    omega
  rw [Fin.val_succ,l,pow_succ,rest]
  ring

end
end EPI.Incidence.Coble.FastCurve
