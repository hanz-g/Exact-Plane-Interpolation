import EPIPaperIShiftNegative

/-! I.14.1. A sequence of inward approximations with any one fixed translation lies in the shrinking region. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

def Shrinking (p : ι → K × K) (w : ι → ℝ) (ε : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ m : ι → ℕ, (∀ i, 0 < m i) → M ≤ radius (realOrders m) →
    radius (unitOrder (realOrders m) - w) ≤ ε (radius (realOrders m)) →
    ∀ d : ℕ, planeExact m p (d+1)

theorem along_ray (s : radius w = 1) {r : ℝ} (h : 0 < r) :
    radius (r • w) = r ∧ unitOrder (r • w) = w := by
  have g : radius (r • w) = r := by rw [radius_smul,abs_of_pos h,s,mul_one]
  refine ⟨g,funext fun i => ?_⟩
  rw [unitOrder,g,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ h.ne']

theorem stays_close (s : radius w = 1)
    (g : Tendsto (fun R => R*ε R) atTop atTop) (M B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ x : ι → ℝ, radius (x - (t:ℝ) • w) ≤ B →
      M ≤ radius x ∧ radius (unitOrder x - w) ≤ ε (radius x) := by
  have u := ((eventually_ge_atTop M).and (eventually_gt_atTop 0)).and
    (g.eventually (eventually_ge_atTop (2*B)))
  obtain ⟨R,hR⟩ := eventually_atTop.1 u
  have l : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [l.eventually (eventually_ge_atTop (R+B)),
    l.eventually (eventually_gt_atTop 0)] with t ht t₀ x a
  change R+B ≤ (t:ℝ) at ht
  change 0 < (t:ℝ) at t₀
  obtain ⟨r,v⟩ := along_ray s t₀
  have d := (abs_le.mp ((radius_sub _ _).trans a)).1
  rw [r] at d
  obtain ⟨⟨hm,hp⟩,he⟩ := hR (radius x) (by linarith)
  have f := scaled_chord x _ hp (show 0 < radius ((t:ℝ) • w) by rwa [r])
  rw [v] at f
  exact ⟨hm,(mul_le_mul_iff_right₀ hp).mp
    (f.trans ((mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)).trans he))⟩

theorem Shrinking.translates (h : Shrinking p w ε) (v : ∀ i, 0 < w i)
    (s : radius w = 1) (g : Tendsto (fun R => R*ε R) atTop atTop) (a : ι → ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ d, planeExact (inward w t + a) p (d+1) := by
  obtain ⟨M,H⟩ := h
  filter_upwards [inward_eventually v,
    stays_close s g M (radius (fun i => (a i:ℝ)+2))] with t ht c
  obtain ⟨m,f⟩ := c _ (ht.translate a)
  exact H _ (fun i => Nat.add_pos_left (ht i).1 _) m f

end
end EPI.Directional
