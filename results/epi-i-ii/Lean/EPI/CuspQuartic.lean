import EPI.CuspResidualMap

/-! Quartics double at the first node and simple at the other nine parametrize all binary quadratics on the normalization, with no kernel. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

open Module

def quartic := systemClass 4 2 1
def decic := systemClass 10 4 3
def relaxedTen := systemClass 10 3 3

theorem decic_split : J + quartic = decic := by
  ext i
  · rfl
  · by_cases a : i = 0 <;> simp [quartic,decic,J,systemClass,a]

theorem add_slow : slow + quartic = relaxedTen := by
  ext i
  · rfl
  · by_cases a : i = 0 <;> simp [relaxedTen,slow,quartic,systemClass,a]

theorem quartic_lower (v : Ten → K × K) : 3 ≤ finrank K (sections v quartic) := by
  have b := signed_lower v (show 0 ≤ quartic.1 by decide)
  have a : 2 + norm quartic - Kdot quartic = 6 := by
    simp [norm_formula,k_formula,quartic,systemClass,Fin.sum_univ_succ]
  rw [a] at b
  omega

variable [CharZero K]

theorem quartic_three (e : FieldOfDefinition →+* K) :
    finrank K (sections (site (point e)) quartic) = 3 := by
  obtain ⟨B,h⟩ := residual_linear (d:=4) (m:=2) (n:=1) (r:=2) e rfl
  have a := LinearMap.finrank_le_finrank_of_injective (residual_injective (by decide) h)
  rw [forms_rank] at a
  exact le_antisymm a (quartic_lower _)

theorem quartic_equiv (e : FieldOfDefinition →+* K) :
    ∃ B : sections (site (point e)) quartic ≃ₗ[K] forms K 2 2,
      ∀ f, residualRelation (point e) 4 2 1 f.val (B f).val := by
  obtain ⟨B,h⟩ := residual_linear (d:=4) (m:=2) (n:=1) (r:=2) e rfl
  have k := residual_injective (by decide) h
  have y : finrank K (sections (site (point e)) quartic) = finrank K (forms K 2 2) := by
    rw [quartic_three,forms_rank]
  exact ⟨LinearEquiv.ofBijective B ⟨k,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    y).mp k⟩,h⟩

theorem quartic_full (e : FieldOfDefinition →+* K) : Full (site (point e)) quartic := by
  have t := quartic_three e
  rw [sections,system_dimension] at t
  have k : BiranII.jetLength (ordersOf quartic) = 12 := by
    simp [BiranII.jetLength,quartic,systemClass,Fin.sum_univ_succ,ordersOf,BiranII.tri]
  refine BiranII.space_onto _ _ _ (by rw [k];decide +kernel) ?_
  rw [BiranII.planeExact,t,k]
  decide +kernel

theorem decic_three [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    h0 (site (point e)) decic = 3 := by
  obtain ⟨_,j,p⟩ := marked_equation e
  have b : pair decic J < 0 := by simp [pair,J,decic,systemClass,Fin.sum_univ_succ]
  rw [j.fixed (sites_injective e) p b,← decic_split,add_sub_cancel_left,
    h0_eq (by decide),quartic_three]

end
end EPI.Incidence.Coble.Cusp
