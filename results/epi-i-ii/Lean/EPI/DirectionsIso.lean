import EPI.DirectionsSystem

/-! Projection is an isomorphism to the system on original sections.
Both the possible relaxation and the auxiliary even zeros are retained. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [DecidableEq I] (A B : Finset (Odd q))

variable (J : Finset (Even q))

def projectSpace : subspace C q F A B J →ₗ[K] V :=
  (fst K V _).comp ((expanded C q F A B).subtype.comp (subspace C q F A B J).subtype)

theorem project_injective : Function.Injective (projectSpace C q F A B J) := by
  rintro ⟨⟨⟨x,z⟩,h⟩,_⟩ ⟨⟨⟨x',z'⟩,h'⟩,_⟩ e
  change x = x' at e
  subst x'
  have b : ((0:V),z-z') ∈ expanded C q F A B := by
    have g := (expanded C q F A B).sub_mem h h'
    rwa [Prod.mk_sub_mk,sub_self] at g
  have g := ((expanded_iff C q F A B _ _).mp b).2.2
  have f := columns_unique q B (z-z') (by
    intro i j
    have a := g i j
    change form K j (F i j 0 + extraColumns q B (z-z') i j) ∈ _ at a
    rwa [map_zero,zero_add] at a)
  have : z = z' := sub_eq_zero.mp f
  subst z'
  rfl

theorem project_range :
    range (projectSpace C q F A B J) = directionSpace C q F A B J := by
  ext x
  constructor
  · rintro ⟨⟨⟨⟨x,z⟩,h⟩,r⟩,rfl⟩
    obtain ⟨a,b,d⟩ := (expanded_iff C q F A B x z).mp h
    exact ⟨a,b,(subspace_iff C q F A B J _).mp r,
      fun i j => to_openRow q B z i j (F i j x) (d i j)⟩
  · rintro ⟨a,b,c,d⟩
    obtain ⟨z,g⟩ := fill_rows q F B x d
    exact ⟨⟨⟨(x,z),(expanded_iff C q F A B _ _).mpr ⟨a,b,g⟩⟩,
      (subspace_iff C q F A B J _).mpr c⟩,rfl⟩

theorem projected_dimension : finrank K (subspace C q F A B J) =
    finrank K (directionSpace C q F A B J) := by
  rw [← project_range,finrank_range_of_inj (project_injective C q F A B J)]

end Cluster

end
end EPI.Quartet
