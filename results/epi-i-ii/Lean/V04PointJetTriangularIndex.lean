import V04PointJetTwoVariableAudit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

namespace PlanarI.V04.PointJet.Triangular
open scoped BigOperators
open Audit

/-- Explicit row labels (i,j) with i+j<n; n=0 gives the empty type. -/
abbrev Index (n : ℕ) := Σ i : Fin n, Fin (n-i.val)

theorem card_index (n : ℕ) : Fintype.card (Index n) = Nat.choose (n+1) 2 := by
  unfold Index
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.add_sub_add_right,ih]
      rw [Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right]

noncomputable def exponent {n : ℕ} (r : Index n) : Fin 2 →₀ ℕ := expPair r.1.val r.2.val

theorem exponent_degree_lt {n : ℕ} (r : Index n) : (exponent r).degree < n := by
  rw [exponent,expPair_degree]
  have h1 := r.1.isLt
  have h2 := r.2.isLt
  omega

theorem exponent_injective {n : ℕ} : Function.Injective (@exponent n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have hik : i=k := by
    apply Fin.ext
    have h₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    simpa [exponent,expPair] using h₀
  subst k
  have hjl : j=l := by
    apply Fin.ext
    have h₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simpa [exponent,expPair] using h₁
  subst l
  rfl

theorem every_low_exponent {n : ℕ} (e : Fin 2 →₀ ℕ) (he : e.degree<n) :
    ∃ r : Index n, exponent r=e := by
  have h : e 0+e 1<n := by
    rw [← expPair_degree,expPair_exhaustive]
    exact he
  let i : Fin n := ⟨e 0,by omega⟩
  let j : Fin (n-i.val) := ⟨e 1,by dsimp [i]; omega⟩
  exact ⟨⟨i,j⟩,expPair_exhaustive e⟩

end PlanarI.V04.PointJet.Triangular
