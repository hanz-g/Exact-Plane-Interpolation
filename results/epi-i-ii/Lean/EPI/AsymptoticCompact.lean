import EPI.AsymptoticDegree

/-! Local thresholds combine on a compact set. Link to the asymptotic cone interface. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {D : Type*} [Fintype D] (L : Type*) [Field L]

def Uniform (Q : Set (D → ℝ)) :=
  ∃ M : ℝ, 0 < M ∧ ∀ m : D → ℕ, unit m ∈ Q → M ≤ radius m → Simultaneous L m

theorem compact_local {Q : Set (D → ℝ)} (hc : IsCompact Q)
    (h : ∀ x ∈ Q, ∃ t ∈ 𝓝 x, Uniform L (Q ∩ t)) : Uniform L Q := by
  apply hc.induction_on (p:=Uniform L)
  · exact ⟨1,zero_lt_one,fun _ a => a.elim⟩
  · rintro s t g ⟨M,u,e⟩
    exact ⟨M,u,fun m b => e m (g b)⟩
  · rintro s t ⟨M,u,e⟩ ⟨N,v,d⟩
    refine ⟨max M N,u.trans_le (le_max_left ..),fun m y a => ?_⟩
    rcases y with b|b
    · exact e m b ((le_max_left ..).trans a)
    · exact d m b ((le_max_right ..).trans a)
  intro x e
  obtain ⟨t,g,h⟩ := h x e
  exact ⟨Q ∩ t,inter_mem_nhdsWithin _ g,h⟩

theorem euclidean (m : D → ℕ) : radius m = BiranII.radius (realOrders m) := by
  simp [radius,normSq,BiranII.radius,realOrders]

theorem direction (m : D → ℕ) : unit m = unitOrder (realOrders m) := by
  rw [unit,euclidean]
  rfl

theorem as_cone {X : Set (D → ℝ)} (w : sphereOpen X)
    (h : ∀ Q, IsCompact Q → Q ⊆ X → Uniform L Q) : asymptoticCone L X := by
  refine ⟨w,fun Q c z => ?_⟩
  obtain ⟨M,_,e⟩ := h Q c z
  refine ⟨M,fun m _ r y d => ?_⟩
  rw [← euclidean] at r
  rw [← direction] at y
  obtain ⟨P,p,g⟩ := e m y r
  exact ⟨P,p,fun x t => ⟨(g x t).1,(g x t).2 _⟩⟩

theorem sphere_equiv (x : D → ℝ) : x ∈ fullSphere D ↔ countSq x = 1 := by
  constructor
  · intro e
    change BiranII.radius x = 1 at e
    rw [countSq,← BiranII.radius_sq,e,one_pow]
  intro g
  change Real.sqrt (countSq x) = 1
  rw [g,Real.sqrt_one]

end
end EPI.Quartet.Asymptotic
