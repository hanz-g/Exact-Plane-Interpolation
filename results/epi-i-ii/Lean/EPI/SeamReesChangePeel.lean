import EPI.SeamLocalDiskCases

/-! Peel the pure initial term off a homogeneous binary form over an arbitrary coefficient ring. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

theorem peel (w : Fin (m+2) → A) :
    Seam.polynomial w = C (w 0) * X 0 ^ (m+1) +
      X 1 * Seam.polynomial (fun i : Fin (m+1) => w i.succ) := by
  rw [Seam.polynomial,Fin.sum_univ_succ,Seam.polynomial,mul_sum]
  congr 1
  · rw [binary_monomial]
    simp
  apply Finset.sum_congr rfl
  intro i _
  rw [binary_monomial,binary_monomial]
  have a : i.succ.rev.val = i.rev.val := by simp [Fin.val_rev]
  rw [a,Fin.val_succ,pow_succ]
  ring

theorem head_tail (k : P.IsHomogeneous (m+1)) :
    ∃ a : A, ∃ Q : Bin A, Q.IsHomogeneous m ∧
      P = C a * X 0 ^ (m+1) + X 1 * Q := by
  let w := fun i : Fin (m+2) => P.coeff (Seam.exponent i)
  exact ⟨w 0,_,poly_hom _,(Seam.expand k).symm.trans (peel w)⟩

theorem constant (k : P.IsHomogeneous 0) : P = C (atPair j h P) := by
  let w := fun i : Fin 1 => P.coeff (Seam.exponent i)
  have b : P = C (w 0) := by
    rw [← Seam.expand k,Seam.polynomial,Fin.sum_univ_one,binary_monomial]
    simp [w]
  rw [b,pair_const]

end
end EPI.Incidence.Coble.ReesChange
