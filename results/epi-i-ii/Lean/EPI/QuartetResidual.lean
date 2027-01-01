import EPI.QuartetPencil

/-! Subtract a multiple of the second pencil generator to remove the
first edge. The opposite edge is then forced by the two remaining marks. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

theorem Q_power_le (a b c d : K × K) (m : ℕ) :
    ((Q a b c d)^m).totalDegree ≤ 2*m := by
  apply (totalDegree_pow ..).trans
  exact (Nat.mul_le_mul_left _ (Q_le a b c d)).trans_eq (mul_comm _ _)

theorem scaled_Q_le (a b c d : K × K) (m : ℕ) (x : K) :
    (C x * (Q a b c d)^m).totalDegree ≤ 2*m := by
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact Q_power_le _ _ _ _ _

theorem subtract (h : General a b c d) (u : Fits a b c d m f)
    (bnd : f.totalDegree ≤ 2*m) :
    ∃ s : K, eqn a b ∣ f - C s * (Q a b c d)^m := by
  have v := (Q_fits a b c d).pow m
  obtain ⟨x,hx⟩ := PlaneLine.critical u.one u.two (by omega)
  obtain ⟨y,hy⟩ := PlaneLine.critical v.one v.two
    ((Q_power_le _ _ _ _ _).trans (by omega))
  have nz : y ≠ 0 := by
    intro z
    rw [map_pow,z,map_zero,mul_zero] at hy
    exact pow_ne_zero m (Q_restrict h) hy
  refine ⟨x/y,PlaneLine.factor (neq h.abc) _ ?_⟩
  rw [map_sub,hx,map_mul,restrict_C,hy,sub_eq_zero,← mul_assoc,
    mul_comm (Polynomial.C _),mul_assoc,← map_mul,div_mul_cancel₀ _ nz]

theorem factor_pair (h : General a b c d) (u : Fits a b c d m f)
    (bnd : f.totalDegree ≤ 2*m) (z : eqn a b ∣ f) : P a b c d ∣ f := by
  obtain ⟨v,rfl⟩ := z
  by_cases t : v = 0
  · rw [t,mul_zero];exact dvd_zero _
  rw [totalDegree_mul_of_isDomain (nonzero h.abc) t,PlaneLine.degree h.abc] at bnd
  have w := forced (neq h.cda) ((off h.abc m).mp u.three)
    ((off h.abd m).mp u.four) (by omega)
  exact mul_dvd_mul (dvd_refl _) w

theorem residual (h : General a b c d) (u : Fits a b c d (m+1) (P a b c d * g)) :
    Fits a b c d m g := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := u
  rw [P,mul_assoc] at h₁ h₂ h₃ h₄
  exact ⟨(off h.cda m).mp (PlaneLine.drop (neq h.abc) h₁),
    (off h.cdb m).mp (drop_right (neq h.abc) h₂),
    PlaneLine.drop (neq h.cda) ((off h.abc _).mp h₃),
    drop_right (neq h.cda) ((off h.abd _).mp h₄)⟩

theorem drop_degree (h : General a b c d)
    (bnd : (P a b c d * g).totalDegree ≤ 2*(m+1)) : g.totalDegree ≤ 2*m := by
  by_cases z : g = 0
  · simp [z]
  rw [totalDegree_mul_of_isDomain (P_nonzero h) z,P_degree h] at bnd
  omega

theorem split (h : General a b c d) (u : Fits a b c d (m+1) f)
    (bnd : f.totalDegree ≤ 2*(m+1)) :
    ∃ (s : K) (g : R K), f = C s * (Q a b c d)^(m+1) + P a b c d * g ∧
      Fits a b c d m g ∧ g.totalDegree ≤ 2*m := by
  obtain ⟨s,hs⟩ := subtract h u bnd
  have v := u.sub (((Q_fits a b c d).pow (m+1)).left (C s))
  have b := (totalDegree_sub ..).trans (max_le bnd (scaled_Q_le a b c d (m+1) s))
  obtain ⟨g,hg⟩ := factor_pair h v b hs
  rw [hg] at v b
  exact ⟨s,g,by rw [← hg];ring,residual h v,drop_degree h b⟩

end
end EPI.Quartet
