import EPI.AsymptoticGrowing

/-! Choose either chamber at the same three marked directions, for all orders at once. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

open Conic SplitPencil EPIOneMarkedRees MvPolynomial
variable {K : Type*} [Field K] {c o : Cluster K} {s x y z : K}

def chart (o : Cluster K) (s x y z : K) :=
  Directions o.v s x y z o.a o.b o.c o.d

def aligned (c o : Cluster K) := ∃ s x y z, chart c s x y z ∧ chart o s x y z

theorem replace_chart [CharZero K] (o : Cluster K) (v : Diagram) :
    ∃ c : Cluster K, c.v = v ∧ aligned c o := by
  obtain ⟨s,x,y,z,e⟩ := (directions o.v o.general).exists
  obtain ⟨l,m,n⟩ := e.distinct o.general
  have h : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨t,ht,g⟩ := (h.and (admissible l m n (one_ne_zero : (1:K) ≠ 0))).exists
  obtain ⟨a,b,c,d,j,r,_⟩ := prescribe v s (pow_ne_zero 2 ht) g
  exact ⟨⟨v,a,b,c,d,j,o.pace⟩,rfl,s,x,y,z,r,e⟩

theorem associated_row (h : chart o s x y z) (w : Orders) (j : ℕ) :
    Associated (w.divisor o j) (common ⟨.evenStar 0,w.p,w.q,w.r⟩ s x y z j) := by
  let v : Diagram := ⟨o.v.core,w.p,w.q,w.r⟩
  have t : Directions v s x y z o.a o.b o.c o.d := ⟨h.first,h.second,h.third⟩
  change Associated (v.G o.a o.b o.c o.d j) (common v s x y z j)
  rw [t.fixed]
  exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr (t.weight_ne _)).map C)

theorem aligned.holds (h : aligned c o) (p : K × K) (w : Orders) (g : R K) :
    withOrders c p w g ↔ withOrders o p w g := by
  obtain ⟨s,x,y,z,a,b⟩ := h
  have r (j : ℕ) := (associated_row a w j).trans (associated_row b w j).symm
  simp only [withOrders,(r _).dvd_iff_dvd_left]

theorem same_effective {J I : Type*} [CharZero K] (u : J ⊕ I → K × K)
    {f q : I → Cluster K} (h : ∀ i, aligned (q i) (f i)) : agrees u f q := by
  intro b y d
  simp only [EffectiveAt,mem_planeSystem,(h _).holds]

theorem realize_all {J I : Type*} [CharZero K] (u : J ⊕ I → K × K)
    (f : I → Cluster K) (v : I → Diagram) :
    ∃ q : I → Cluster K, (∀ i, (q i).v = v i) ∧ agrees u f q := by
  choose q a b using fun i => replace_chart (f i) (v i)
  exact ⟨q,a,same_effective u b⟩

end
end EPI.Quartet.Asymptotic
