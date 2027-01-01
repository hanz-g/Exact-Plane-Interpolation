import EPI.AsymptoticRegion

/-! Vary the auxiliary plane configuration from chart to chart. This open cone may now be substituted in BiranII.transport. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable (K L : Type*) [Field K] [CharZero K] [Field L] [CharZero L]
  {J I : Type*} [Fintype J] [Fintype I]

theorem compact_region {Q : Set (Input J I)} (c : IsCompact Q)
    (g : Q ⊆ region K J I) : Uniform L Q := by
  apply compact_local _ c
  intro x a
  obtain ⟨_,u,hp,f,h⟩ := g a
  obtain ⟨t,y,b,e⟩ := exists_mem_nhds_isClosed_subset ((open_allowed u f).mem_nhds h)
  refine ⟨t,y,on_compacts u f hp (c.inter_right b) ?_ L⟩
  intro z w
  exact Allowed.degree _ _ (e w.2) (g w.1).1.2

theorem open_nef_cone (J I : Type*) [Fintype J] [Fintype I] :
    asymptoticCone L (region K J I) :=
  as_cone L region_open fun _ => compact_region K L

theorem open_nef (u : J ⊕ I → K × K) (f : I → Cluster K)
    (hp : Function.Injective u) {x : Input J I} (s : x ∈ positiveSphere _)
    (g : ∀ i, 0 < excess (transform x) i)
    (m : kappa (transform x) + 2 < ∑ i, excess (transform x) i)
    (h : Neighborhood u f (transform x)) :
    ∃ X, x ∈ X ∧ asymptoticCone L X := by
  refine ⟨region K J I,⟨s,u,hp,f,g,?_,h⟩,open_nef_cone K L J I⟩
  linarith [budget_eq (transform x)]

end
end EPI.Quartet.Asymptotic
