import BiranIIOriginalMovingDirectionDistinctNearRoster
import BiranIINativeOriginalDirectionAllSlopeRows
import EPI.NearIdeal

/-! The three directions of the unchanged original quartet, including
the vertical possibility, are exactly the three actual normalized Rees
pivot directions. The original withOrders condition is equivalent to
the literal three strict-transform jets. -/
namespace BiranII.OriginalClusterNearStrictRows
open EPIOneMarkedRees MvPolynomial EPI.Leading EPI.Adjoint
open EPI.Quartet EPI.Quartet.Cluster EPI.PlaneLine
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.NativeOriginalDirectionAllSlopeRows
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

def originalClusterThirdRay (o : Cluster k) : k × k :=
  if o.v.core.star then o.d-o.a else o.c-o.b

/-- The literal original third factor, not an independently selected
direction, is used in the second pivot when its first coordinate is zero. -/
private theorem original_line_factor_associated (a b : k × k) (h : a ≠ b) :
    Associated (top 1 (eqn a b))
      (originalDirectionLinearFactor (originalNearPivot (b-a)) (originalNearSlope (b-a))) := by
  rw [EPI.Adjoint.Near.leading]
  let d := b-a
  change Associated (eqn 0 d)
    (originalDirectionLinearFactor (originalNearPivot d) (originalNearSlope d))
  have hD : d ≠ 0 := sub_ne_zero.mpr h.symm
  classical
  by_cases hx : d.1 = 0
  · have hy : d.2 ≠ 0 := by
      intro hy
      exact hD (Prod.ext hx hy)
    have hrev : (1 : Fin 2).rev = 0 := by decide
    have he : eqn (0 : k × k) d = C (-d.2) * originalDirectionLinearFactor 1 0 := by
      simp [eqn,hx,originalDirectionLinearFactor,hrev]
    have hUnit : IsUnit (C (-d.2) : R k) :=
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hy)).map C
    rw [he,show originalNearPivot d = 1 by simp [originalNearPivot,hx],
      show originalNearSlope d = 0 by simp [originalNearSlope,hx]]
    exact (associated_isUnit_mul_left_iff hUnit).mpr (Associated.refl _)
  · have hrev : (0 : Fin 2).rev = 1 := by decide
    have hmul : d.1 * (d.2/d.1) = d.2 := mul_div_cancel₀ d.2 hx
    have he : eqn (0 : k × k) d = C d.1 * originalDirectionLinearFactor 0 (d.2/d.1) := by
      simp only [eqn,Prod.fst_zero,Prod.snd_zero,sub_zero,map_zero,
        originalDirectionLinearFactor,hrev]
      rw [mul_sub,← mul_assoc,← map_mul,hmul]
    have hUnit : IsUnit (C d.1 : R k) := (isUnit_iff_ne_zero.mpr hx).map C
    rw [he,show originalNearPivot d = 0 by simp [originalNearPivot,hx],
      show originalNearSlope d = d.2/d.1 by simp [originalNearSlope,hx]]
    exact (associated_isUnit_mul_left_iff hUnit).mpr (Associated.refl _)

theorem actual_original_cluster_factor_associations (o : Cluster k) :
    Associated (EPI.Adjoint.Near.A o)
      (originalDirectionLinearFactor (originalNearPivot (o.b-o.a)) (originalNearSlope (o.b-o.a))) ∧
    Associated (EPI.Adjoint.Near.B o)
      (originalDirectionLinearFactor (originalNearPivot (o.c-o.a)) (originalNearSlope (o.c-o.a))) ∧
    Associated (EPI.Adjoint.Near.D o)
      (originalDirectionLinearFactor (originalNearPivot (originalClusterThirdRay o))
        (originalNearSlope (originalClusterThirdRay o))) := by
  refine ⟨original_line_factor_associated o.a o.b (neq o.general.abc),
    original_line_factor_associated o.a o.c (neq o.general.ac.abc),?_⟩
  by_cases h : o.v.core.star = true
  · simpa [EPI.Adjoint.Near.D,Diagram.edge,originalClusterThirdRay,h] using
      original_line_factor_associated o.a o.d (neq o.general.ad.abc)
  · simpa [EPI.Adjoint.Near.D,Diagram.edge,originalClusterThirdRay,h] using
      original_line_factor_associated o.b o.c (neq o.general.bc.abc)

/-- Original ordered triple of tangent directions of the same diagram.
Its third entry is the actual star or triangle edge, not a new ray. -/
def originalClusterRayRoster (o : Cluster k) (i : Fin 3) : k × k :=
  if i = 0 then o.b-o.a else if i = 1 then o.c-o.a else originalClusterThirdRay o

private theorem det_reverse {a b : k × k}
    (h : a.1*b.2-a.2*b.1 ≠ 0) : b.1*a.2-b.2*a.1 ≠ 0 := by
  intro hz
  exact h (by linear_combination -hz)

/-- Generality of the actual original quartet implies that all three
directions are pairwise nonparallel, in both diagram branches. -/
theorem actual_original_cluster_ray_roster_nonparallel (o : Cluster k) :
    ∀ i j : Fin 3, i ≠ j →
      (originalClusterRayRoster o i).1*(originalClusterRayRoster o j).2 -
        (originalClusterRayRoster o i).2*(originalClusterRayRoster o j).1 ≠ 0 := by
  let A := o.b-o.a
  let B := o.c-o.a
  let D := originalClusterThirdRay o
  have hAB : A.1*B.2-A.2*B.1 ≠ 0 := o.general.abc
  have hAD : A.1*D.2-A.2*D.1 ≠ 0 := by
    by_cases h : o.v.core.star = true
    · simpa [A,D,originalClusterThirdRay,h,EPI.PlaneLine.area] using o.general.abd
    · intro hz
      apply hAB
      simp [A,B,D,originalClusterThirdRay,h] at hz ⊢
      linear_combination hz
  have hBD : B.1*D.2-B.2*D.1 ≠ 0 := by
    by_cases h : o.v.core.star = true
    · simpa [B,D,originalClusterThirdRay,h,EPI.PlaneLine.area] using o.general.ac.abd
    · intro hz
      apply hAB
      simp [A,B,D,originalClusterThirdRay,h] at hz ⊢
      linear_combination hz
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hAB
  · exact hAD
  · exact det_reverse hAB
  · exact (hij rfl).elim
  · exact hBD
  · exact det_reverse hAD
  · exact det_reverse hBD
  · exact (hij rfl).elim

private theorem weight_associated {a b : R k} (h : Associated a b) (m : ℕ) (f : R k) :
    Weight a m f ↔ Weight b m f :=
  forall_congr' (fun j => (h.pow_pow (n := m-j)).dvd_iff_dvd_left)

theorem actual_original_cluster_with_orders_strict_rays
    (o : Cluster k) (p : k × k) (w : Orders) (f : R k) :
    withOrders o p w f ↔ f ∈ markedIdeal p ^ w.l ∧
      strict p (originalNearPivot (o.b-o.a)) w.l f ∈
        markedIdeal (0,originalNearSlope (o.b-o.a)) ^ w.p ∧
      strict p (originalNearPivot (o.c-o.a)) w.l f ∈
        markedIdeal (0,originalNearSlope (o.c-o.a)) ^ w.q ∧
      strict p (originalNearPivot (originalClusterThirdRay o)) w.l f ∈
        markedIdeal (0,originalNearSlope (originalClusterThirdRay o)) ^ w.r := by
  rw [← EPI.Adjoint.Near.node_iff,EPI.Adjoint.Near.mem_node,EPI.Adjoint.ordinary]
  refine and_congr_right fun hOrd => ?_
  obtain ⟨ha,hb,hd⟩ := actual_original_cluster_factor_associations o
  exact and_congr
    ((weight_associated ha (w.l+w.p) (EPI.PolynomialJet.shift p f)).trans
      (actual_original_direction_strict_weighted_rows p (originalNearPivot (o.b-o.a))
        (originalNearSlope (o.b-o.a)) w.l w.p f hOrd).symm)
    (and_congr
      ((weight_associated hb (w.l+w.q) (EPI.PolynomialJet.shift p f)).trans
        (actual_original_direction_strict_weighted_rows p (originalNearPivot (o.c-o.a))
          (originalNearSlope (o.c-o.a)) w.l w.q f hOrd).symm)
      ((weight_associated hd (w.l+w.r) (EPI.PolynomialJet.shift p f)).trans
        (actual_original_direction_strict_weighted_rows p (originalNearPivot (originalClusterThirdRay o))
          (originalNearSlope (originalClusterThirdRay o)) w.l w.r f hOrd).symm))

end
end BiranII.OriginalClusterNearStrictRows
