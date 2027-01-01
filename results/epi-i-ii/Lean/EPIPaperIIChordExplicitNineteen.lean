import EPIPaperIIChordSeedCaps

/-! Two explicit nineteen-point cones with their minimum sufficient scales. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! Nine weights 1/√10 and ten weights 1/10, with a reusable cap radius test. -/
open EPI.Directional EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds square)

abbrev Labels := Fin 9 ⊕ Fin 10
abbrev Outer := Fin 9 ⊕ Unit

def target : Labels → ℝ := insertBlock (center Outer) equalUnit

theorem target_left (i : Fin 9) : target (.inl i) = 1/EPI.Tail.r := rfl
theorem target_right (i : Fin 10) : target (.inr i) = 1/10 := by
  change (1/EPI.Tail.r)*(1/EPI.Tail.r) = 1/10
  rw [← sq,div_pow,square,one_pow]

theorem outer_weight :
    (center Outer (.inr ()))^2 = 1/10 ∧
      0.316227766 ≤ center Outer (.inr ()) ∧ radius (headBlock (center Outer)) ≤ 0.948683299 := by
  have p : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  have e : (center Outer (.inr ()))^2 = 1/10 := by
    rw [center,div_pow,square,one_pow]
  refine ⟨e,(le_div_iff₀ p).mpr (by linarith [root_bounds.2]),?_⟩
  have h := outer_radius (center Outer)
  rw [(center_mem (α := Outer) (by simp [Outer])).2,e] at h
  apply le_of_sq_le_sq _ (by norm_num)
  linarith

theorem nineteen {j : Row} (C : MixedStrip j) (E : EPI.Ten.Nagata.StripUpper)
    {h B : ℝ} (hp : 0 ≤ h) (hu : h ≤ 0.000134397)
    (hs : sineSq h ≤ 1/10*sineSq j.rho) (hr : h < j.rho)
    (hx : seedCut j + 1 ≤ B) (hy : seedCut j ≤ 0.31610026*B)
    (hk : 2.081138831 ≤ B*(j.rho-h)) :
    exactThroughout K (cap target h) B := by
  have hw := center_mem (α := Outer) (by simp [Outer])
  have ho := seed_at (K := K) C E (α := Outer) (by simp [Outer])
  refine transport_at hw equal_pos ho (seed C E) ?_ ?_ ?_ ?_ (by norm_num) hr hx hy ?_
  · rwa [outer_weight.1]
  · nlinarith
  · cases j <;> norm_num [Row.rho]
  · have hl := mul_le_mul_of_nonneg_right outer_weight.2.1
      (show 0 ≤ 1-h^2/2 by nlinarith)
    have hi := mul_le_mul outer_weight.2.2 hu hp (by norm_num)
    nlinarith
  · refine le_trans ?_ hk
    unfold seamError
    rw [Fintype.card_fin]
    norm_num only [Nat.cast_ofNat]
    change (EPI.Tail.r+1)/2 ≤ _
    linarith [root_bounds.2]
end

section
/-! Two rational radii rounded down and fully explicit scale thresholds. -/
open EPI.Directional EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds square)

theorem nineteen_large (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper) :
    exactThroughout K (cap target 0.00013439679782) 5002017 := by
  apply nineteen C E <;> norm_num [Row.rho,sineSq,seedCut]

theorem nineteen_small (C : MixedStrip .all) (E : EPI.Ten.Nagata.StripUpper) :
    exactThroughout K (cap target 0.00000094868329) 1014539 := by
  apply nineteen C E <;> norm_num [Row.rho,sineSq,seedCut]

theorem sine_limits :
    1/10*sineSq 0.000425 < sineSq 0.00013439679783 ∧
    1/10*sineSq 0.000003 < sineSq 0.00000094868330 := by
  norm_num [sineSq]
end

end
end BiranII.Chord
