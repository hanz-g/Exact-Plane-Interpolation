import EPIMixedEventualResidual

/-! One set of choices for all the ranks and the two residual dimensions in Proposition 4.1. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

variable {K : Type*} [Field K] {v : Ten → K × K}

structure Ready (v : Ten → K × K) (D : Div) (P : Powers) (z : ℚ) : Prop where
  even : 2 ∣ P.a
  contact : Contact P z
  delta : pair (residual D P) slow < euler (residual D P) - euler D ∧
    euler (residual D P) - euler D < pair (residual D P) fast - 1
  slow_rank : 0 < slowLoss D P.a P.b (floorSum P.b z) ∧
    slowLoss D P.a P.b (floorSum P.b z) < pair (residual D P) slow ∧
    2*pair (residual D P) slow < P.b
  fast_rank : 0 < fastLoss D P.a (floorSum P.b z) ∧ fastLoss D P.a (floorSum P.b z) < P.a ∧
    P.a < pair (residual D P) fast - 3
  degree : fast.1 ≤ (residual D P).1 ∧ slow.1 ≤ (residual D P).1
  actual : Correct v (residual D P-fast) ∧ Correct v (residual D P-slow)
  dimensions : (h0 v (residual D P-fast):ℤ) = max 0 (euler (residual D P-fast)) ∧
    (h0 v (residual D P-slow):ℤ) = max 0 (euler (residual D P-slow))

theorem Chosen.ready {m c : ℝ} (h : Chosen (numbers D) P z m (euler D) c)
    (a : Nonnegative (residual D P-fast)) (b : Nonnegative (residual D P-slow))
    (f : Correct v (residual D P-fast)) (s : Correct v (residual D P-slow)) :
    Ready v D P z := by
  obtain ⟨t,u,w,j,k,l,r,y,o⟩ := h.links
  refine ⟨h.even,h.contact,by rw [t]; exact ⟨u,w⟩,⟨j,k,l⟩,⟨r,y,o⟩,?_,⟨f,s⟩,?_⟩
  · exact ⟨sub_nonneg.mp a.1,sub_nonneg.mp b.1⟩
  · rw [h0_eq a.1,h0_eq b.1]
    exact ⟨f,s⟩

def select (D : Div) (m : ℝ) := (numbers D).powers m (euler D)
def speed (D : Div) (m : ℝ) := (numbers D).velocity (select D m)

variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}

theorem Along.powers (h : Along l q m r (fun _ => 1)) :
    Near l (fun i => select (q i) (m i)) m :=
  h.data.powers (fun i => euler (q i))

theorem Along.ready [IsAlgClosed K] (h : Along l q m r (fun _ => 1)) (s : SurfaceTest v) :
    ∀ᶠ i in l, Ready v (q i) (select (q i) (m i)) (speed (q i) (m i)) := by
  have t := h.residual_limit h.powers
  have a := t.fixed fast
  have b := t.fixed slow
  have k := h.data.chosen (fun i => euler (q i)) (c:=0.4) (by norm_num)
  filter_upwards [k,a.size,b.size,a.expected s (c:=0.4) (by norm_num),
    b.expected s (c:=0.4) (by norm_num)] with i c u d e f
  obtain ⟨x,y⟩ := c.gaps
  exact c.ready u.1 d.1 (e x) (f y)

end
end EPI.Mixed
