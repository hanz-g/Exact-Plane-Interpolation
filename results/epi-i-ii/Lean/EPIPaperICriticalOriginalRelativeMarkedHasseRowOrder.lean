import EPIPaperICriticalOriginalRelativeMarkedHasseFreeQuotient
import Mathlib.LinearAlgebra.Pi

/-! Identify the integral marked quotient in the original BiranII row
order: at total degree j the native slot a has exponents (a, a.rev). -/
namespace EPIPaperI.CriticalOriginalRelativeMarkedHasseRowOrder
open MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalOriginalRelativeMarkedHasseTruncation
open EPIPaperI.CriticalOriginalRelativeMarkedHasseFreeQuotient

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private def markedHasseRowIndex (n : ℕ) :
    (Σ j : Fin n, Fin (j.val + 1)) → MarkedHasseIndex n := fun a =>
  ⟨EPI.PolynomialJet.index a.2.val a.2.rev.val, by
    rw [EPI.PolynomialJet.index_fst, EPI.PolynomialJet.index_snd, Fin.add_rev_cast]
    exact a.1.isLt⟩

def markedHasseRowIndexEquiv (n : ℕ) :
    (Σ j : Fin n, Fin (j.val + 1)) ≃ MarkedHasseIndex n := by
  refine Equiv.ofBijective (markedHasseRowIndex n) ⟨?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨l, b⟩ h
    have hx : a.val = b.val := by
      simpa only [markedHasseRowIndex, EPI.PolynomialJet.index_fst] using
        congrArg (fun d : MarkedHasseIndex n => d.val 0) h
    have hy : a.rev.val = b.rev.val := by
      simpa only [markedHasseRowIndex, EPI.PolynomialJet.index_snd] using
        congrArg (fun d : MarkedHasseIndex n => d.val 1) h
    have hl : j = l := Fin.ext ((Fin.add_rev_cast a).symm.trans
      ((congrArg₂ (fun x y : ℕ => x + y) hx hy).trans (Fin.add_rev_cast b)))
    subst l
    have hb : a = b := Fin.ext hx
    subst b
    rfl
  · intro d
    let j : Fin n := ⟨d.val 0 + d.val 1, d.property⟩
    let a : Fin (j.val + 1) := ⟨d.val 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    refine ⟨⟨j, a⟩, Subtype.ext ?_⟩
    have ha : a.rev.val = d.val 1 := by
      have h := Fin.add_rev_cast a
      change d.val 0 + a.rev.val = d.val 0 + d.val 1 at h
      exact Nat.add_left_cancel h
    apply Finsupp.ext
    intro e
    fin_cases e
    · exact EPI.PolynomialJet.index_fst _ _
    · exact (EPI.PolynomialJet.index_snd _ _).trans ha

def actualMarkedPowerOriginalHasseRows (p : Marks k) (i : Fin 10) (n : ℕ) :
    (Plane k ⧸ (mark p i) ^ n) ≃ₗ[Base k] BiranII.Lower (Base k) n :=
  (actualMarkedPowerHasseEquiv p i n).trans
    ((LinearEquiv.funCongrLeft (Base k) (Base k) (markedHasseRowIndexEquiv n)).trans
      (LinearEquiv.piCurry (Base k) (fun (j : Fin n) (_ : Fin (j.val + 1)) => Base k)))

theorem actualMarkedPowerOriginalHasseRows_apply (p : Marks k) (i : Fin 10)
    (n : ℕ) (F : Plane k) (j : Fin n) (a : Fin (j.val + 1)) :
    actualMarkedPowerOriginalHasseRows p i n (Ideal.Quotient.mk ((mark p i) ^ n) F) j a =
      (shiftToMarkedOrigin (markCoordinate (p i)) F).coeff (EPI.PolynomialJet.index a.val a.rev.val) :=
  actualMarkedPowerHasseEquiv_mk p i n F (markedHasseRowIndex n ⟨j, a⟩)

def actualOrderedFatPointOriginalHasseTargets (p : Marks k) (n : Fin 10 → ℕ) :
    (∀ i : Fin 10, Plane k ⧸ (mark p i) ^ n i) ≃ₗ[Base k] BiranII.Targets (Base k) n :=
  LinearEquiv.piCongrRight (fun i : Fin 10 => actualMarkedPowerOriginalHasseRows p i (n i))

end
end EPIPaperI.CriticalOriginalRelativeMarkedHasseRowOrder
