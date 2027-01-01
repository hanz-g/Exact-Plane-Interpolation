import EPIPaperIShrinkingStrict

/-! The same configuration works for every direction and every shrinking function, with only generic exactness as input. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

def GenericShrinking (L : Type*) [Field L] (w : ι → ℝ) (ε : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ m : ι → ℕ, (∀ i, 0 < m i) → M ≤ radius (realOrders m) →
    radius (unitOrder (realOrders m) - w) ≤ ε (radius (realOrders m)) →
    ∀ d : ℕ, genericExact L m (d+1)

theorem GenericShrinking.at_marks (h : GenericShrinking L w ε)
    (c : ∀ m d, planeDim m p d = genericDim m d) : Shrinking p w ε := by
  obtain ⟨M,u⟩ := h
  refine ⟨M,fun m i r f d => ?_⟩
  obtain ⟨x,_,g⟩ := generic_witness (u m i r f d)
  exact le_antisymm ((c _ _).le.trans ((genericDim_le _ x _).trans_eq g)) (space_lower _ _ _)

theorem generic_fourteen_one (c : ∀ m d, planeDim m p d = genericDim m d)
    (v : ∀ i, 0 < w i) (s : radius w = 1) (l : 3 < ∑ i, w i)
    (a : ∀ R, 0 < R → 0 < ε R) (g : Tendsto (fun R => R*ε R) atTop atTop)
    (h : GenericShrinking L w ε) : StrictAt p w :=
  proposition_fourteen_one v s l (fun R r => (a R r).le) g (h.at_marks c)

theorem same_marks_for_all (ι K : Type*) [Fintype ι] [Field K] [CharZero K] [Uncountable K] :
    ∃ p : ι → K × K, Function.Injective p ∧
      (∀ m d, planeDim m p d = genericDim m d) ∧
      ∀ (w : ι → ℝ) (ε : ℝ → ℝ), (∀ i, 0 < w i) → radius w = 1 → 3 < ∑ i, w i →
        (∀ R, 0 < R → 0 < ε R) → Tendsto (fun R => R*ε R) atTop atTop →
        GenericShrinking K w ε → StrictAt p w := by
  obtain ⟨p,j,c⟩ := minimum_all (ι:=ι) (K:=K)
  exact ⟨p,j,c,fun _ _ => generic_fourteen_one c⟩

end
end EPI.Directional
