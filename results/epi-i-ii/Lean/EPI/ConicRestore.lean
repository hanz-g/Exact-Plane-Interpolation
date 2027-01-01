import EPI.ConicProduct

/-! Return the critical lift to the actual four marked ideals. The
fixed factors contribute an explicitly regular correction. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

namespace Model
variable (w : Model o s)

def adjust (p : R K) := lower (o.v.fixedDegree 0) (w.divisor 0)*p

include w in
theorem l_pos : 0 < o.v.l := by
  have h := w.heights
  omega

theorem restored :
    ∀ᶠ t in cofinite, ∀ P Q,
      Lift (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) w.e (count o) P Q →
      ∃ f : R K, f ∈ system o.v.w (w.motion t).points o.v.l ∧
        top o.v.l f = o.fixed*P ∧ top (o.v.l-1) f = o.fixed*Q+w.adjust P := by
  filter_upwards [w.association_iff 0,w.points] with t a b
  rintro P Q ⟨f,h,l⟩
  rw [w.first,w.side,w.last] at h
  have d := w.lifted _ l
  have k : o.v.l-1+1 = o.v.l := Nat.sub_add_cancel w.l_pos
  have u := d.leading
  rw [k] at u
  refine ⟨w.divisor 0*f,?_,u,d.next⟩
  rw [Nat.add_zero] at a
  rw [a,b,mem_system]
  refine ⟨?_,marks_iff.mp (restore o.v h)⟩
  have r := o.v.split_degree 0
  rw [o.v.rest_zero,Nat.add_zero] at r
  have y := l.bound
  rw [height_eq,w.deg] at y
  have t₁ := Diagram.power (degree_le (w.seed.a t) (w.seed.b t)) (o.v.p-0)
  have t₂ := Diagram.power (degree_le (w.seed.a t) (w.seed.c t)) (o.v.q-0)
  have t₃ := Diagram.power (show (o.v.edge (w.seed.a t) (w.seed.b t)
      (w.seed.c t) (w.seed.d t)).totalDegree ≤ 1 from by
    unfold Diagram.edge
    split <;> exact degree_le _ _) (o.v.r-0)
  rw [affine_prod,r]
  exact (totalDegree_mul ..).trans (Nat.add_le_add t₁
    ((totalDegree_mul ..).trans (Nat.add_le_add t₂
      ((totalDegree_mul ..).trans (Nat.add_le_add t₃ y)))))

end Model

end
end EPI.Quartet.Conic
