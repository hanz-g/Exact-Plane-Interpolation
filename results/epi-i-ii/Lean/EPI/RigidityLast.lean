import EPI.RigidityGeneric

/-! Reaching the last layer. The expansion of the assembled section and its displaced form requires no vanishing assumption on the local rows. -/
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

def lastOnly (p : R K) : Levels → R K := Pi.single (Fin.last 11) p

theorem assemble_last (j p : R K) (h : K) :
    assemble j h (lastOnly p) = (h^11) • p := by
  rw [assemble,eval_poly,sum_eq_single (Fin.last 11)]
  · simp [lastOnly,smul_eq_C_mul,mul_comm]
  · intro i _ d
    simp only [lastOnly,Pi.single_eq_of_ne d,zero_mul]
  simp

theorem assemble_sub (j : R K) (h : K) (w r : Levels → R K) :
    assemble j h (w-r) = assemble j h w - assemble j h r := by
  simp only [assemble,eval_poly,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem assemble_shift (s : Data K) (h : K) (b : s.aux 0 = 0) :
    shift (move h s.velocity) (assemble s.sextic h s.layers) =
      assemble s.sextic h (s.rows h) := by
  have t := displaced h s.velocity s.sextic
  rw [rows_eq]
  unfold Seam.row
  rw [assemble,assemble,combine _ _ b,translated_eval,eval_poly]
  simp only [map_sum,map_mul,map_pow,shift_C,t,Function.comp_apply,mul_comm (C h) (secant h s.velocity s.sextic)]

theorem local_form {a : ℕ} {p : K × K} (u : j ∈ markedIdeal p ^ 2)
    (l : ℕ → ℕ) (h : K)
    (b : ∀ i, w i - lastOnly q i ∈ markedIdeal p ^ l i.val)
    (t : ∀ i : Levels, a ≤ l i.val + 2*i.rev.val) :
    assemble j h w - h ^ 11 • q ∈ markedIdeal p ^ a := by
  rw [← assemble_last j q h,← assemble_sub]
  exact accumulate u l b t

end
end EPI.Incidence.Coble.Rigidity
