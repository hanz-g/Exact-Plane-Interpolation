import EPICobleSignedBinomial
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
/-! The exact signed Laurent jet monomial from §13.6. Its
multiplicative convolution is proved symbolically by signed
Vandermonde identities, so a shift by z^(-varpi) preserves all
weighted rows when the tested graph point has nonzero base
coordinate. This proof does not evaluate any finite certificate. -/
noncomputable section
namespace EPI.CobleSignedLaurentJet
open EPI.CobleSignedBinomial
open scoped BigOperators
set_option autoImplicit false
universe u v
variable (K : Type u) [Field K]

def signedLaurentJet (b : K) (i j : ℤ) (l n : ℕ) : K :=
  signedChoose K j n *
    signedChoose K (i+2*j-2*(n:ℤ)) l *
    b^(i+2*j-2*(n:ℤ)-(l:ℤ))

theorem signed_laurent_jet_multiplication (b : K) (hb : b≠0)
    (i j i' j' : ℤ) (l n : ℕ) :
    signedLaurentJet K b (i+i') (j+j') l n =
      ∑ a ∈ Finset.antidiagonal n, ∑ c ∈ Finset.antidiagonal l,
        signedLaurentJet K b i j c.1 a.1 *
          signedLaurentJet K b i' j' c.2 a.2 := by
  unfold signedLaurentJet
  rw [signed_choose_vandermonde K j j' n,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a.1+a.2=n := Finset.mem_antidiagonal.mp ha
  have he : i+i'+2*(j+j')-2*(n:ℤ) =
      (i+2*j-2*(a.1:ℤ))+(i'+2*j'-2*(a.2:ℤ)) := by
    have hcast := congrArg (fun x : ℕ => (x:ℤ)) ha'
    push_cast at hcast
    linarith
  rw [he,signed_choose_vandermonde K _ _ l,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  have hc' : c.1+c.2=l := Finset.mem_antidiagonal.mp hc
  have he' : (i+2*j-2*(a.1:ℤ))+(i'+2*j'-2*(a.2:ℤ))-(l:ℤ) =
      (i+2*j-2*(a.1:ℤ)-(c.1:ℤ))+(i'+2*j'-2*(a.2:ℤ)-(c.2:ℤ)) := by
    have hcast := congrArg (fun x : ℕ => (x:ℤ)) hc'
    push_cast at hcast
    linarith
  rw [he',zpow_add₀ hb]
  ring

variable {C : Type v} [Fintype C]

def signedLaurentWeightedRows (b : K) (u : ℕ)
    (i j : C→ℤ) (x : C→K) : Prop :=
  ∀ l n : ℕ, l+2*n<u → ∑ c, x c * signedLaurentJet K b (i c) (j c) l n=0

theorem signed_laurent_weighted_rows_shift_forward
    (b : K) (hb : b≠0) (u : ℕ) (i j : C→ℤ) (x : C→K) (v : ℤ)
    (h : signedLaurentWeightedRows K b u i j x) :
    signedLaurentWeightedRows K b u i (fun c => j c+v) x := by
  classical
  intro l n hln
  have he : ∀ c : C, signedLaurentJet K b (i c) (j c+v) l n =
      ∑ a ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal l,
        signedLaurentJet K b (i c) (j c) s.1 a.1 *
          signedLaurentJet K b 0 v s.2 a.2 := by
    intro c
    simpa only [add_zero] using signed_laurent_jet_multiplication K b hb (i c) (j c) 0 v l n
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  simp_rw [←mul_assoc,←Finset.sum_mul]
  have hna := Finset.mem_antidiagonal.mp ha
  have hls := Finset.mem_antidiagonal.mp hs
  rw [h s.1 a.1 (by omega),zero_mul]

theorem signed_laurent_weighted_rows_shift_iff
    (b : K) (hb : b≠0) (u : ℕ) (i j : C→ℤ) (x : C→K) (v : ℤ) :
    signedLaurentWeightedRows K b u i (fun c => j c+v) x ↔
      signedLaurentWeightedRows K b u i j x := by
  constructor
  · intro h
    have he := signed_laurent_weighted_rows_shift_forward K b hb u i
      (fun c => j c+v) x (-v) h
    simpa only [add_neg_cancel_right] using he
  · exact signed_laurent_weighted_rows_shift_forward K b hb u i j x v

end EPI.CobleSignedLaurentJet
