import EPI.TorsionCriterion

/-! All multiples of a primitive null class on a marked deformation of the Coble sample. The full Hilbert function is determined by the double class. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Marked
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {e : FieldOfDefinition →+* K}

theorem MarkedPair.criterion (t : MarkedPair p (site (point e)) w) (u : Primitive a) (n : ℕ) :
    h0 w (n • a) < h0 w ((n+1) • a) ↔ Even (n+1) ∧ h0 w (a+a) = 2 := by
  obtain ⟨_,_,_,_,c⟩ := t.frame u
  exact c.criterion n

theorem MarkedPair.rigid (t : MarkedPair p (site (point e)) w) (u : Primitive a)
    (z : h0 w (a+a) = 1) (n : ℕ) : h0 w (n • a) = 1 := by
  induction n with
  | zero => rw [zero_smul,h0_zero]
  | succ n ih =>
    have h := (u.multiples e t.dim (n+1)).1
    have k := (t.criterion u n).not.mpr (by omega)
    omega

theorem MarkedPair.pencil (t : MarkedPair p (site (point e)) w) (u : Primitive a)
    (z : h0 w (a+a) = 2) (n : ℕ) : h0 w (n • a) = n/2+1 := by
  obtain ⟨_,_,_,_,c⟩ := t.frame u
  induction n with
  | zero => rw [zero_smul,h0_zero]
  | succ n ih =>
    have h := (u.multiples e t.dim (n+1)).2
    have j := tower_base c.right n
    have k := t.criterion u n
    rw [Nat.even_iff] at k
    omega

theorem MarkedPair.dichotomy (t : MarkedPair p (site (point e)) w) (u : Primitive a) :
    (∀ n : ℕ, h0 w (n • a) = 1) ∨ (∀ n : ℕ, h0 w (n • a) = n/2+1) :=
  (u.second e t.dim).imp (t.rigid u) (t.pencil u)

end
end EPI.Incidence.Coble.Torsion
