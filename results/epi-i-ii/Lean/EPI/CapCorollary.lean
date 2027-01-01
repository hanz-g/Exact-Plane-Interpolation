import EPI.CapKappa

/-! Part II Corollary 11.5. The exactness implication also works in dimensions 35 and 36 without a positive canonical pairing. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

variable {J : Type*} [Fintype J] {b : ℕ} {x : Input J (Fin b)}

theorem numerical (h : Inside x) (e : Sorted x) (r : Fintype.card J ≤ 3)
    (n : 37 ≤ Fintype.card (Labels J (Fin b))) :
    (∀ i, 0 < excess (transform x) i) ∧ 0 < kappa (transform x) ∧
      kappa (transform x) + 2 < ∑ i, excess (transform x) i :=
  ⟨height h e.withinRows,kappa_pos h n,(degree_condition h e r (by omega)).margin⟩

variable {K : Type*} [Field K] [CharZero K]
  (u : J ⊕ Fin b → K × K) (f : Fin b → Cluster K)

theorem exact_near (hp : Function.Injective u) (h : Inside x) (e : Sorted x)
    (r : Fintype.card J ≤ 3) (n : 35 ≤ Fintype.card (Labels J (Fin b)))
    (w : Neighborhood u f (transform x))
    (L : Type*) [Field L] [CharZero L] :
    ∃ X, x ∈ X ∧ asymptoticCone L X := by
  have a := degree_condition h e r n
  exact open_nef K L u f hp ⟨positive h,(sphere_equiv x).mpr h.sphere⟩ a.positive a.margin w

end Cap

end
end EPI.Quartet.Asymptotic
