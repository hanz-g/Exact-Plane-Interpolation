import EPIPaperICommonFiniteMarkOrientation

/-! One bounded period certificate for all angular and absolute trials up to mean two million. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! The bounded strip and the absolute strip share one box in the actual plane coordinates. -/
open FastCurve Matrix FirstNormalNativeConductor
open EPI.Mixed.Effective EPI.Incidence.Coble.TwoWeights.Applications
open FirstNormalNativeConductor (actualOriginalFiniteMarkLabel actual_original_finite_mark_label_succ)
variable {m : Ten → ℤ} {j : Row} {d : ℤ}
open Effective.Ten
variable {k b : ℤ} {P : Powers} {z₀ : ℚ} {x : Site} {f : ℝ} {a₀ : Absolute.Zone}

structure Size (D : Coble.Div) (b : ℤ) : Prop where
  scale : 99999 ≤ mean D.2
  bound : mean D.2 ≤ 2000000
  relative : mass D.2 ≤ 0.00000361 * (mean D.2)^2
  fixed : mass D.2 ≤ 7228000
  degree : 3.16227*mean D.2 ≤ D.1 ∧ (D.1:ℝ) ≤ 3.16230*mean D.2
  power : 0.0895*mean D.2 ≤ b ∧ (b:ℝ) ≤ 0.093*mean D.2

theorem Size.dev (h : Size D b) (i : Ten) :
    -0.0019*mean D.2 ≤ deviation D.2 i ∧ deviation D.2 i ≤ 0.0019*mean D.2 := by
  have q := spread_one D.2 i
  have p : 0 < mean D.2 := by linarith only [h.scale]
  have w : (deviation D.2 i)^2 ≤ (0.0019*mean D.2)^2 := by
    linarith only [q,h.relative,sq_nonneg (deviation D.2 i)]
  rw [← sq_abs (deviation D.2 i)] at w
  have g := abs_le.mp (le_of_sq_le_sq w (by positivity))
  rwa [neg_mul]

theorem scatter_nodes (D : Coble.Div) :
    spread (marks D actualOriginalFiniteMarkLabel) (mean D.2) ≤ mass D.2 := by
  let e := Equiv.ofBijective actualOriginalFiniteMarkLabel actual_original_finite_mark_label_bijective
  rw [← variance,Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact (Equiv.sum_comp e (fun i => (deviation D.2 i.succ)^2)).le

theorem centered_number (D : Coble.Div) :
    ((numbers D).x:ℝ) = 19*mean D.2 - 6*(D.1:ℝ) - deviation D.2 0 := by
  rw [first_identity,k_formula,deviation,mean,total]
  push_cast
  ring
end

section
/-! Recover the two nonresonance conditions on the actual labeling, including all allowed endpoints. -/
open FastCurve Matrix FirstNormalNativeConductor
open EPI.Mixed.Effective EPI.Incidence.Coble.TwoWeights.Applications
open FirstNormalNativeConductor (actualOriginalFiniteMarkLabel actual_original_finite_mark_label_succ)
variable {m : Ten → ℤ} {j : Row} {d : ℤ}
open Effective.Ten
variable {k b : ℤ} {P : Powers} {z₀ : ℚ} {x : Site} {f : ℝ} {a₀ : Absolute.Zone}

theorem Size.room (h : Size D b) (e : b-1 ≤ k) (f : k ≤ b) :
    0.13*mean D.2 ≤ exponent D actualOriginalFiniteMarkLabel k ∧ |exponent D actualOriginalFiniteMarkLabel k| ≤ 410000 := by
  have r : (b:ℝ)-1 ≤ k := by exact_mod_cast e
  have t : (k:ℝ) ≤ b := by exact_mod_cast f
  have p := h.dev 0
  have u := h.dev (actualOriginalFiniteMarkLabel 8).succ
  unfold deviation at p u
  have a : 0.13*mean D.2 ≤ exponent D actualOriginalFiniteMarkLabel k ∧ (exponent D actualOriginalFiniteMarkLabel k:ℝ) ≤ 410000 := by
    rw [exponent,marks]
    push_cast
    rw [centered_number,deviation]
    constructor <;> linarith only [p.1,p.2,u.1,u.2,r,t,h.degree.1,h.degree.2,
      h.power.1,h.power.2,h.scale,h.bound]
  refine ⟨a.1,abs_le.mpr ⟨?_,?_⟩⟩
  · exact_mod_cast (show (-410000:ℝ) ≤ exponent D actualOriginalFiniteMarkLabel k by linarith only [a.1,h.scale])
  exact_mod_cast a.2

/-- Only the scalar test varies between a cap and the separate absolute strip. -/
theorem Size.pass_using (h : Size D b) (o : Oriented D.2)
    (test : ∀ {k : ℤ}, |k| ≤ 410000 → spread (marks D actualOriginalFiniteMarkLabel)
        (mean D.2) ≤ 7228000 → 0.13*mean D.2 ≤ k → 0 < mean D.2 →
        ¬ residue (marks D actualOriginalFiniteMarkLabel) k) :
    Two D actualOriginalFiniteMarkLabel b := by
  have ok (k : ℤ) (e : b-1 ≤ k) (l : k ≤ b) : OpenAt D actualOriginalFiniteMarkLabel k := by
    obtain ⟨j,u⟩ := h.room e l
    exact ⟨(o.2 D.1).at_degree _, fun v => test u ((scatter_nodes D).trans h.fixed)
      j (by linarith only [h.scale]) (inverse_forces v)⟩
  exact ⟨ok _ le_rfl (by omega),ok _ (by omega) le_rfl⟩

theorem Size.pass (h : Size D b) (o : Oriented D.2) : Two D actualOriginalFiniteMarkLabel b :=
  h.pass_using o fun a p => small_scatter a p ((scatter_nodes D).trans h.relative)

/-- Both angular statements in Theorem B use just one modular equation. -/
theorem Size.pass_cap (h : Size D b) (o : Oriented D.2)
    (c : Effective.Cone j (mean D.2) (Effective.Ten.norm D.2)) :
    Two D actualOriginalFiniteMarkLabel b := by
  have y := c.spread.le.trans
    (mul_le_mul_of_nonneg_right j.parameters.2.2.1 (sq_nonneg _))
  exact h.pass_using o fun a p => single_row a p ((scatter_nodes D).trans y)

theorem Size.room_x (h : Size D b) : 5 ≤ (numbers D).x := by
  have p := h.dev 0
  have c : (5:ℝ) ≤ (numbers D).x := by
    rw [centered_number]
    linarith only [h.scale,h.degree.2,p.2]
  exact_mod_cast c
end

section
/-! Both quantitative strips supply all inequalities needed by the finite period certificate. -/
open FastCurve Matrix FirstNormalNativeConductor
open EPI.Mixed.Effective EPI.Incidence.Coble.TwoWeights.Applications
open FirstNormalNativeConductor (actualOriginalFiniteMarkLabel actual_original_finite_mark_label_succ)
variable {m : Ten → ℤ} {j : Row} {d : ℤ}
open Effective.Ten
variable {k b : ℤ} {P : Powers} {z₀ : ℚ} {x : Site} {f : ℝ} {a₀ : Absolute.Zone}

theorem trial_size (t : Trial j D P z₀ x f)
    (c : Effective.Cone j (mean D.2) (Effective.Ten.norm D.2))
    (e : mean D.2 ≤ 2000000) : Size D P.b := by
  have h := t.numeric.box
  have m := t.physical.1
  have g := h.scale
  have u : 99999 ≤ j.mean := by cases j <;> norm_num [Row.mean]
  have r : 99999 ≤ mean D.2 := by rw [← m]; exact u.trans g
  have a : mass D.2 ≤ 0.000001807 * (mean D.2)^2 :=
    c.spread.le.trans (mul_le_mul_of_nonneg_right j.parameters.2.2.1 (sq_nonneg _))
  have p : 0 < mean D.2 := by linarith only [r]
  refine ⟨r,e,?_,?_,?_,?_⟩
  · exact a.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · linarith only [a,pow_le_pow_left₀ p.le e 2]
  · have k := h.degree
    rw [m,t.physical.2.1] at k
    cases j <;> norm_num [Row.v] at k <;> constructor <;> linarith only [k.1,k.2,r]
  have w := h.size.slow
  rw [m,t.exact.slow] at w
  constructor <;> linarith only [r,w.1,w.2]

theorem fixed_size (t : FixedTrial a₀ D P z₀ x f) (g : Effective.Ten.Fixed D.2 D.1)
    (e : mean D.2 ≤ 2000000) : Size D P.b := by
  have r := g.scale
  have p : 0 < mean D.2 := by linarith only [r]
  have h := t.numeric.box
  refine ⟨by linarith only [r],e,?_,?_,?_,?_⟩
  · linarith only [g.spread,r,mul_le_mul_of_nonneg_right r p.le,
      show mean D.2^2 = mean D.2 * mean D.2 by ring]
  · linarith only [g.spread,e]
  · have k := h.degree
    rw [t.physical.1,t.physical.2.1] at k
    constructor <;> linarith only [k.1,k.2,r]
  have w := h.width.slow
  rw [t.physical.1,t.exact.slow] at w
  exact ⟨w.1.le,w.2.le⟩
end

section
/-! Preserve the strip and the minimum penalty while choosing the orientation before the plane degree. -/
open FastCurve Matrix FirstNormalNativeConductor
open EPI.Mixed.Effective EPI.Incidence.Coble.TwoWeights.Applications
open FirstNormalNativeConductor (actualOriginalFiniteMarkLabel actual_original_finite_mark_label_succ)
variable {m : Ten → ℤ} {j : Row} {d : ℤ}
open Effective.Ten
variable {k b : ℤ} {P : Powers} {z₀ : ℚ} {x : Site} {f : ℝ} {a₀ : Absolute.Zone}
open SmoothingWithArcs EPI.Directional BiranII EPIShared.ActualAtSitesMatrix

theorem ordered_strip (h : CapOrder m) :
    ∃ τ : Equiv.Perm Ten, Oriented (m ∘ τ) ∧
      ∀ d : ℝ, strip (m ∘ τ) d = strip m d := by
  obtain ⟨τ,e,o⟩ := orient_perm h
  refine ⟨τ,o,fun y => ?_⟩
  simp only [strip,deviation,(perm m τ).1,Function.comp_apply,e]

theorem angular_order {q : TenOrders} (h : InCap j q) (a : ∃ i k, q i ≠ q k) :
    ∃ σ : Equiv.Perm Ten, Oriented (signed q ∘ σ) ∧
      Effective.Cone j (mean (signed q ∘ σ)) (Effective.Ten.norm (signed q ∘ σ)) ∧
      ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
        Band j (capStrip (planeData (q ∘ σ) d)) := by
  obtain ⟨σ,u,c,y⟩ := h.labels a
  obtain ⟨τ,o,l⟩ := ordered_strip u
  refine ⟨τ.trans σ,o,?_,fun d e b => ?_⟩
  · rw [(perm _ _).1,(perm _ _).2]
    exact h.cone
  change Band j (strip ((signed q ∘ σ) ∘ τ) (↑(d:ℤ)))
  rw [l]
  exact y d e b

theorem absolute_order (a : ∃ i k, m i ≠ m k) :
    ∃ σ : Equiv.Perm Ten, Oriented (m ∘ σ) ∧ Best (m ∘ σ) 0 := by
  obtain ⟨σ,h,b⟩ := fixed_order a
  obtain ⟨τ,e,o⟩ := orient_perm h
  refine ⟨τ.trans σ,o,fun i => ?_⟩
  change penalty (deviation ((m ∘ σ) ∘ τ) 0) ≤ penalty (deviation ((m ∘ σ) ∘ τ) i)
  simpa only [deviation,(perm (m ∘ σ) τ).1,Function.comp_apply,e] using b (τ i)
end

end
end EPI.Elliptic.FiniteMark
