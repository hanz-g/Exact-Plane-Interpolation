import EPI.IncidenceNodes

/-! The marked parametrization, incidence velocities and arithmetic choice on a single field of definition. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

open EPI.Period EPI.Tail EPI.Moment.Rotation

/-- The affine and binary tests on the normalization. This statement
does not take the genus computation for the projective image as an axiom. -/
structure Properties {K : Type*} [Field K] (x : Point K) : Prop where
  equations : value system x = 0
  conditions : Open x
  simple_solution : IsUnit (jac x).det
  no_base : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → triple x a b ≠ 0
  line_fiber : ∀ u : K, binaryY x u 1 = 0 ↔ u=0 ∨ ∃ i, root x i = u
  ordinary_first : determinant (triple x 1 0) (dTriple x 0 1 1 0) (dTriple x 1 0 0 1) ≠ 0
  ordinary_rest : ∀ i : Fin 9,
    let s := Term.atPoint x (left i)
    let t := Term.atPoint x (right i)
    determinant (onLine x s) (dTriple x s 1 1 0) (dTriple x t 1 1 0) ≠ 0
  junctions : Walk x longPath [7,2,0,8,3,1,6] ∧ Walk x shortPath [5,4]
  velocities : ∀ b y, ∃! r, Twelve x b y r
  nonperiodic : ∀ n : ℕ, 0 < n → periodOf x ^ n ≠ 1
  choices : ∀ {d m : ℕ}, Strip d m → 8184 ≤ m →
    ∃ r : Model d m, r.Ranks ∧ Clean (periodOf x) d m r.b

theorem data {K : Type*} [Field K] [CharZero K] (e : FieldOfDefinition →+* K) :
    Properties (point e) := by
  have h := opens e
  have s := point_solves e
  refine ⟨s,h,point_unit e,fun _ _ => base_free h s,roots_line h s,first_transverse h,
    transverse h,paths h s,independent e,period_order e,?_⟩
  intro d m v l
  obtain ⟨r,t,q⟩ := all_embeddings (L:=K) v l
  exact ⟨r,t,q e⟩

theorem marked_data (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    Properties (marked K) := data (embed K)

theorem over_number_field : Properties modelPoint := data (RingHom.id FieldOfDefinition)

theorem complex : Properties (marked ℂ) := marked_data ℂ

end Marked

end
end EPI.Incidence
