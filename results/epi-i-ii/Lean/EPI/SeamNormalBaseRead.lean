import EPI.SeamNormalBaseCone

/-! Recover a projective parameter by the ratio in either nonzero row. -/
namespace EPI.Incidence.Coble.NormalBase
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.PlaneBlowup
variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K} {x : Point K}
variable {i k l : Fin 2} {u v z w : Fin 2 → K} {P B : Fin 3 → K}
variable {j : Ten} {n : Node} {b : Bool} {F : H 3 K} {p : K × K}
variable {f : H 2 K} {q : Fin 2 → H 3 K} {a c : K}

def Encodes (M : Fin 2 → Fin 2 → K) (u : Fin 2 → K) :=
  u ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ ∀ i k, M i k = c * u i ^ 3 * u k

variable {M : Fin 2 → Fin 2 → K}

theorem Encodes.diag (h : Encodes M u) (i : Fin 2) : M i i ≠ 0 ↔ u i ≠ 0 := by
  obtain ⟨_,c,d,f⟩ := h
  rw [f]
  exact ⟨fun k r => k (by rw [r,mul_zero]),fun g =>
    mul_ne_zero (mul_ne_zero d (pow_ne_zero _ g)) g⟩

theorem Encodes.opens (h : Encodes M u) : ∃ i, M i i ≠ 0 := by
  obtain ⟨i,t⟩ := Function.ne_iff.mp h.1
  exact ⟨i,(h.diag i).mpr t⟩

theorem Encodes.read (h : Encodes M u) (i k : Fin 2) :
    M i k * u i = M i i * u k := by
  obtain ⟨_,_,_,f⟩ := h
  rw [f,f];ring

theorem Encodes.unique (h : Encodes M u) (d : Encodes M v) : Parallel u v := by
  obtain ⟨i,t⟩ := h.opens
  intro j k
  apply mul_left_cancel₀ (pow_ne_zero 2 t)
  linear_combination - M i i * v k * (h.read i j) - u i * M i j * (d.read i k)
    + M i i * v j * (h.read i k) + u i * M i k * (d.read i j)

theorem Encodes.scale (h : Encodes M u) (r : c ≠ 0) : Encodes M (c • u) := by
  obtain ⟨v,t,d,f⟩ := h
  refine ⟨smul_ne_zero r v,t/c^4,div_ne_zero d (pow_ne_zero _ r),fun i k => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,f]
  field_simp
end
end EPI.Incidence.Coble.NormalBase
