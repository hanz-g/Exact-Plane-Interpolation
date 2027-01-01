import EPI.CoblePencil

/-! The exact single section and all upper bounds on a marked generic fiber. The pencil assertion in degree two is kept separate. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

variable {L : Type*} [Field L] {y : Ten → L × L}

theorem Primitive.multiples [CharZero K] [IsAlgClosed K]
    (u : Primitive a) (e : FieldOfDefinition →+* K)
    (h : Dominates (site (point e)) y) (n : ℕ) :
    1 ≤ h0 y (n • a) ∧ h0 y (n • a) ≤ n/2+1 :=
  ⟨h0_positive.mpr ((u.toNull.effective y).multiple n),
   (h.all_h0 _).trans_eq (u.sample_all e n)⟩

theorem Primitive.first [CharZero K] [IsAlgClosed K]
    (u : Primitive a) (e : FieldOfDefinition →+* K)
    (h : Dominates (site (point e)) y) : h0 y a = 1 :=
  le_antisymm ((h.all_h0 _).trans_eq (u.sample_one e)) (h0_positive.mpr (u.toNull.effective y))

theorem Primitive.second [CharZero K] [IsAlgClosed K]
    (u : Primitive a) (e : FieldOfDefinition →+* K)
    (h : Dominates (site (point e)) y) :
    h0 y (a+a) = 1 ∨ h0 y (a+a) = 2 := by
  have p := u.multiples e h 2
  rw [two_smul] at p
  omega

theorem Primitive.geometric [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (u : Primitive a) (e : FieldOfDefinition →+* K)
    (h : Dominates (site (point e)) y) (i : Function.Injective y) :
    Integral y a ∧ Integral y (a+canonical) ∧ h0 y a = 1 ∧ h0 y (a+canonical) = 1 ∧
    ∀ n : ℕ, 1 ≤ h0 y (n • a) ∧ h0 y (n • a) ≤ n/2+1 := by
  have p := (sample_bound e).transfer h
  obtain ⟨x,z⟩ := u.prime_pair p i
  exact ⟨x,z,u.first e h,u.adjacent_one p i,u.multiples e h⟩

theorem Primitive.generic [IsAlgClosed L] (u : Primitive a) (h : EPI.Ten.VeryGeneral y) :
    Integral y a ∧ Integral y (a+canonical) ∧ h0 y a = 1 ∧ h0 y (a+canonical) = 1 ∧
    ∀ n : ℕ, 1 ≤ h0 y (n • a) ∧ h0 y (n • a) ≤ n/2+1 := by
  apply u.geometric (embed ℂ) _ h.inj
  intro m d
  rw [h.minimum]
  exact EPIShared.ActualAtSitesMatrix.genericDim_le _ _ _

end
end EPI.Incidence.Coble
