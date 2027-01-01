import EPI.TransverseBounds

/-! The two ordinary polynomials underlying an infinitesimal section have the same degree bound. Read their coefficients by the same monomial positions. -/
namespace EPI.Incidence.Coble.Transverse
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
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}

def residue (K : Type*) [Field K] : D K →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

theorem base_coeff (d : Fin 2 →₀ ℕ) (P : Bin (D K)) :
    (MvPolynomial.map (residue K) P).coeff d = (P.coeff d).fst := by
  rw [coeff_map];rfl

theorem dual_coeff (P : Bin (D K)) (d : Fin 2 →₀ ℕ) :
    (dual K P).fst.coeff d = (P.coeff d).fst ∧
      (dual K P).snd.coeff d = (P.coeff d).snd := by
  induction P using MvPolynomial.induction_on generalizing d with
  | C c =>
    rw [dual_C]
    simp only [dc,jet_fst,jet_snd,coeff_C]
    split <;> exact ⟨rfl,rfl⟩
  | add a b u v =>
    simp only [map_add,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,(u d).1,(u d).2,(v d).1,(v d).2,and_self]
  | mul_X a i u =>
    rw [map_mul,dual_X]
    have w : dual K a * Bridge.fixed (X i) =
        jet ((dual K a).fst * X i) ((dual K a).snd * X i) := by
      refine TrivSqZeroExt.ext rfl ?_
      change (dual K a).fst * 0 + (dual K a).snd * X i = _
      rw [mul_zero,zero_add,jet_snd]
    simp only [w,jet_fst,jet_snd,coeff_mul_X']
    split
    · exact u _
    exact ⟨rfl,rfl⟩

theorem dual_fst (P : Bin (D K)) : (dual K P).fst = MvPolynomial.map (residue K) P := by
  ext d
  rw [base_coeff,(dual_coeff P d).1]

theorem dual_degree (P : Bin (D K)) : (dual K P).snd.totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro i h
  apply le_totalDegree
  rw [MvPolynomial.mem_support_iff]
  intro k
  have y := MvPolynomial.mem_support_iff.mp h
  rw [(dual_coeff P i).2,k] at y
  exact y rfl

end
end EPI.Incidence.Coble.Transverse
