import EPI.AsymptoticCompact

/-! Openness in incoming directions, including ties and changes of the auxiliary marking. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J : Type*} [Field K] [CharZero K] [Fintype J] [Fintype I]
  (u : J ⊕ I → K × K) (f : I → Cluster K)

theorem open_neighborhood : IsOpen {z | Neighborhood u f z} := by
  rw [isOpen_iff_mem_nhds]
  intro z g
  change ∀ᶠ y in 𝓝 z, Neighborhood u f y
  change Neighborhood u f z at g
  simpa only [Neighborhood,eventually_nhdsWithin_iff,eventually_eventually_nhds] using g

def Allowed (x : Input J I) :=
  (∀ i, 0 < excess (transform x) i) ∧ cost (transform x) < 1 ∧ Neighborhood u f (transform x)

theorem open_allowed : IsOpen {x | Allowed u f x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x e
  rcases e with ⟨a,b,c⟩
  have y : ∀ᶠ z in 𝓝 x, ∀ i, 0 < excess (transform z) i := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt
      ((continuous_excess i).comp continuous_transform).continuousAt (a i)
  have d : ∀ᶠ z in 𝓝 x, cost (transform z) < 1 :=
    (continuous_cost.comp continuous_transform).continuousAt.eventually_lt continuousAt_const b
  have g := ((open_neighborhood u f).preimage continuous_transform).mem_nhds (x:=x) c
  exact y.and (d.and g)

def region (K J I : Type*) [Field K] [CharZero K] [Fintype J] [Fintype I] : Set (Input J I) :=
  {x | x ∈ positiveSphere _ ∧ ∃ u : J ⊕ I → K × K, Function.Injective u ∧
    ∃ f : I → Cluster K, Allowed u f x}

theorem region_open : sphereOpen (region K J I) := by
  let U := {x : Input J I | (∀ i, 0 < x i) ∧ ∃ u : J ⊕ I → K × K, Function.Injective u ∧
    ∃ f : I → Cluster K, Allowed u f x}
  refine ⟨fun _ g => g.1,U,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨a,v,h,g,b⟩
    have y : ∀ᶠ z in 𝓝 x, ∀ i, 0 < z i := by
      apply eventually_all.mpr
      intro i
      exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (a i)
    filter_upwards [y,(open_allowed v g).mem_nhds b] with z l m
    exact ⟨l,v,h,g,m⟩
  ext x
  exact ⟨fun y => ⟨y.1.2,y.1.1,y.2⟩,fun y => ⟨⟨y.2.1,y.1⟩,y.2.2⟩⟩

theorem Allowed.degree {x : Input J I} (h : Allowed u f x) (e : x ∈ fullSphere _) :
    DegreeCase x ∧ Neighborhood u f (transform x) :=
  ⟨⟨(sphere_equiv _).mp e,h.1,by linarith [h.2.1,budget_eq (transform x)]⟩,h.2.2⟩

end
end EPI.Quartet.Asymptotic
