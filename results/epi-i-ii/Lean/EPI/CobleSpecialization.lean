import EPI.CobleProjection

/-! Specialization of any ten marked points through the vanishing of integral polynomials. Rank semicontinuity holds for the same signed class and all orders. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open BiranII Module EPIShared.ActualAtSitesMatrix EPIShared.MarkedRankOpen
variable {L : Type*} [Field L] {y : Ten → L × L}

def Specializes (y : Ten → L × L) (v : Ten → K × K) :=
  ∀ F, specialize y F = 0 → specialize v F = 0

theorem Specializes.trans {T : Type*} [Field T] {w : Ten → T × T}
    (g : Specializes w y) (h : Specializes y v) : Specializes w v :=
  fun _ t => h _ (g _ t)

theorem Specializes.dim (h : Specializes y v) (n : Ten → ℕ) (d : ℕ) :
    planeDim n y d ≤ planeDim n v d := by
  let M := universalMatrix ℤ n d
  have l : (M.map (specialize v)).rank ≤ (M.map (specialize y)).rank := by
    obtain ⟨i,j,t⟩ := (le_rank_iff_minor M (specialize v)).mp le_rfl
    exact (le_rank_iff_minor M (specialize y)).mpr ⟨i,j,mt (h _) t⟩
  have p := rank_add_planeDim n v d
  have q := rank_add_planeDim n y d
  unfold M at l
  omega

theorem effective_iff : Effective v a ↔
    0 ≤ a.1 ∧ 0 < planeDim (ordersOf a) v (a.1.toNat+1) := by
  rw [Effective,← system_dimension,← Nat.ne_zero_iff_zero_lt]
  refine and_congr_right fun _ => ?_
  have u : finrank K (sections v a) = 0 ↔ sections v a = ⊥ := Submodule.finrank_eq_zero
  exact (Submodule.ne_bot_iff _).symm.trans (not_congr u.symm)

def Dominates (v : Ten → K × K) (y : Ten → L × L) :=
  ∀ n d, planeDim n y d ≤ planeDim n v d

theorem Dominates.effective (h : Dominates v y) (g : Effective y a) : Effective v a := by
  rw [effective_iff] at g ⊢
  exact ⟨g.1,g.2.trans_le (h _ _)⟩

theorem Specializes.effective (h : Specializes y v) (g : Effective y a) : Effective v a :=
  Dominates.effective h.dim g

def ProjectionBound (y : Ten → L × L) :=
  ∀ ⦃a⦄, Effective y a → Admissible a

theorem sample_bound [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ProjectionBound (site (point e)) := fun _ t => effective_admissible e t

theorem ProjectionBound.transfer (p : ProjectionBound v) (h : Dominates v y) :
    ProjectionBound y := fun _ g => p (h.effective g)

theorem deformation_bound [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (h : Specializes y (site (point e))) : ProjectionBound y :=
  (sample_bound e).transfer h.dim

end
end EPI.Incidence.Coble
