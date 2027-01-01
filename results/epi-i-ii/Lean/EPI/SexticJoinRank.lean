import EPI.SexticRayRank

/-! The sextic before and after a first-row restriction. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

variable (K : Type*) [Field K] [CharZero K]

theorem ordinary_peel (i j n k : ℕ) (e : n ≤ i+j) :
    ordinary K (n+k) (i+k) (j+k) =
      multiple (eqn (A K) (B K) ^ k) (ordinary K n i j) := by
  ext f
  rw [ordinary_iff,mem_multiple]
  constructor
  · rintro ⟨d,u,v,l⟩
    obtain ⟨g,rfl,a,b,c⟩ := peel (area_first K) e k d u v
    refine ⟨g,ordinary_iff.mpr ⟨a,b,c,fun l' => ?_⟩,rfl⟩
    exact (off_power (outside l') k).mp (l l')
  rintro ⟨g,h,rfl⟩
  obtain ⟨d,u,v,l⟩ := ordinary_iff.mp h
  refine ⟨?_,add_power u (eqn_mem _ _) _, add_power v (eqn_mem_right _ _) _,
    fun l' => (off_power (outside l') k).mpr (l l')⟩
  apply (totalDegree_mul ..).trans
  apply le_trans (Nat.add_le_add (totalDegree_pow ..) d)
  rw [PlaneLine.degree (area_first K)]
  omega

theorem ordinary_dim :
    finrank K (ordinary K 6 5 4) = 2 := by
  change finrank K (ordinary K (3+3) (2+3) (1+3)) = _
  rw [ordinary_peel K 2 1 3 3 (by decide),multiple_rank
    (pow_ne_zero _ (PlaneLine.nonzero (area_first K))),cubic_dim]

omit [CharZero K] in
theorem vanished {W : Submodule K (R K)} (h : ∀ f ∈ W, f = 0) : W = ⊥ := by
  exact eq_bot_iff.mpr fun f hf => h f hf

theorem raised_first : ordinary K 6 6 4 = ⊥ := by
  change ordinary K (2+4) (2+4) (0+4) = _
  rw [ordinary_peel K 2 0 2 4 (by decide),vanished K (fun _ => residual_double)]
  exact Submodule.map_bot _

theorem raised_second : ordinary K 6 5 5 = ⊥ := by
  change ordinary K (2+4) (1+4) (1+4) = _
  rw [ordinary_peel K 1 1 2 4 (by decide),vanished K (fun _ => residual_simple)]
  exact Submodule.map_bot _

end Sextic

end
end EPI.Quartet
