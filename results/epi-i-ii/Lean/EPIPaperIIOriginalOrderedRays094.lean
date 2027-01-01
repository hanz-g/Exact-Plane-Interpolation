import BiranIIOriginalIntrinsicChartData
import BiranIIOriginalClusterSingleRayTransport

/-! An ordered triple of pairwise distinct points on each exceptional
line is enough for the geometric assertions of II, §11. Only one
representative ever needs to be rescaled. -/

namespace BiranII.OrderedRays
open EPI.PlaneLine EPI.Quartet BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterSingleRayTransport BiranII.OriginalIntrinsicChartData
noncomputable section
set_option autoImplicit false
universe u v w
variable {k : Type u} [Field k] {J : Type w}

/-- The input vectors represent three different points of each projective line. -/
def Distinct (D : J → Fin 3 → k × k) : Prop :=
  ∀ j i l, i ≠ l → (D j i).1 * (D j l).2 - (D j i).2 * (D j l).1 ≠ 0

theorem realize [Infinite k] (x y z : k × k)
    (hxy : x.1*y.2-x.2*y.1 ≠ 0) (hxz : x.1*z.2-x.2*z.1 ≠ 0)
    (hyz : y.1*z.2-y.2*z.1 ≠ 0) :
    ∃ r : k, r ≠ 0 ∧ General (0 : k × k) (rayScale r x) y z := by
  classical
  have h : area y z (0 : k × k) ≠ 0 := by
    convert hyz using 1
    simp [area]
    ring
  obtain ⟨r,hr,hline⟩ : ∃ r : k, r ≠ 0 ∧ area y z (rayScale r x) ≠ 0 := by
    by_cases g : area y z x = 0
    · obtain ⟨r,e⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at e
      refine ⟨r,e.1,?_⟩
      have m : area y z (rayScale r x) = r * area y z x + (1-r) * area y z 0 := by
        simp [area,rayScale]
        ring
      rw [m,g,mul_zero,zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm e.2)) h
    · exact ⟨1,one_ne_zero,by simpa [rayScale] using g⟩
  refine ⟨r,hr,?_,?_,h,hline⟩
  · simpa only [area,rayScale,Prod.fst_zero,Prod.snd_zero,sub_zero,← mul_assoc,mul_sub]
      using mul_ne_zero hr hxy
  · simpa only [area,rayScale,Prod.fst_zero,Prod.snd_zero,sub_zero,← mul_assoc,mul_sub]
      using mul_ne_zero hr hxz

theorem same_marks [Infinite k] {I : Type v} [Fintype I] [Fintype J]
    (p : I ⊕ J → k × k) (D : J → Fin 3 → k × k) (hD : Distinct D) :
    ∃ o : J → Cluster k, ∀ C : Data p,
      (fun r : J × Fin 3 => C.mark r.1 (originalClusterRayRoster (o r.1) r.2)) =
      (fun r : J × Fin 3 => C.mark r.1 (D r.1 r.2)) := by
  classical
  choose u hu hv using fun j => realize (D j 0) (D j 1) (D j 2)
    (hD j 0 1 (by decide)) (hD j 0 2 (by decide)) (hD j 1 2 (by decide))
  let o : J → Cluster k := fun j =>
    ⟨⟨.evenStar 1,0,0,0⟩,0,rayScale (u j) (D j 0),D j 1,D j 2,hv j,⟨1,by decide,1,one_ne_zero⟩⟩
  refine ⟨o,fun C => ?_⟩
  funext ⟨j,i⟩
  fin_cases i
  · simpa [o,originalClusterRayRoster,Data.mark] using
      actual_original_near_ray_scale_same_mark p (.inr j) (C.s j) (C.a j) (C.e j)
        (C.hKeep j) (D j 0) (u j) (hu j)
  · simp [o,originalClusterRayRoster]
  · simp [o,originalClusterRayRoster,originalClusterThirdRay,Core.star]

variable {I : Type v} [Fintype I] [Fintype J]
  (p : I ⊕ J → k × k) (hp : Function.Injective p)

/-- Choose the charts once for the ordered proper points. -/
def charts : Data p := Classical.choice (actual_original_intrinsic_chart_data_nonempty p hp)

/-- The same ordered infinitely near marks are used for all weights, scales and degrees. -/
def marks (D : J → Fin 3 → k × k) :=
  fun r : J × Fin 3 => (charts p hp).mark r.1 (D r.1 r.2)

theorem marks_eq (D : J → Fin 3 → k × k) (C : Data p) :
    marks p hp D = fun r : J × Fin 3 => C.mark r.1 (D r.1 r.2) := by
  funext ⟨j,i⟩
  exact (charts p hp).hIndep j (C.s j) (C.a j) (C.e j) (C.hCoe j) (C.hKeep j) (D j i)

theorem realize_marks [Infinite k] (D : J → Fin 3 → k × k) (hD : Distinct D) :
    ∃ o : J → Cluster k, ∀ C : Data p,
      (fun r : J × Fin 3 => C.mark r.1 (originalClusterRayRoster (o r.1) r.2)) =
      marks p hp D := by
  obtain ⟨o,ho⟩ := same_marks p D hD
  exact ⟨o,fun C => (ho C).trans (marks_eq p hp D C).symm⟩

end
end BiranII.OrderedRays
