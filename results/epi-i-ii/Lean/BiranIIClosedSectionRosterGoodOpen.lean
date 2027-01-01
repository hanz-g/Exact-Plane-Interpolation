import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Working with the actual schemes S and E and their section arrows,
remove the finite collection of closed collision loci on S. This is
independent of any chosen construction of the relative scheme E. -/
namespace BiranII.ClosedSectionRosterGoodOpen
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

abbrev RosterDistinctPair (ν : Type w) := {z : ν × ν // z.1 ≠ z.2}

def rosterCollisionSet {S B : Scheme.{u}} {ν : Type w}
    (m : ν → (S ⟶ B)) : Set ↥S :=
  ⋃ z : RosterDistinctPair ν, (m z.val.2) ⁻¹' Set.range (m z.val.1)

theorem rosterCollisionSet_isClosed {S B : Scheme.{u}} {ν : Type w} [Finite ν]
    (m : ν → (S ⟶ B)) (hs : ∀ a, IsClosedImmersion (m a)) :
    IsClosed (rosterCollisionSet m) := by
  change IsClosed (⋃ z : RosterDistinctPair ν, (m z.val.2) ⁻¹' Set.range (m z.val.1))
  apply isClosed_iUnion_of_finite
  intro z
  let _ : IsClosedImmersion (m z.val.1) := hs z.val.1
  exact (m z.val.1).isClosedEmbedding.isClosed_range.preimage (m z.val.2).continuous

private theorem not_mem_rosterCollisionSet_iff {S B : Scheme.{u}} {ν : Type w}
    (m : ν → (S ⟶ B)) (f : B ⟶ S) (he : ∀ a, m a ≫ f = 𝟙 S) (x : ↥S) :
    x ∉ rosterCollisionSet m ↔ Pairwise (fun a b : ν => m a x ≠ m b x) := by
  have hm (a : ν) (y : ↥S) : f (m a y) = y :=
    (Scheme.Hom.comp_apply (m a) f y).symm.trans
      ((congrArg (fun u : S ⟶ S => u y) (he a)).trans (show (𝟙 S : S ⟶ S) y = y from rfl))
  change (x ∉ ⋃ z : RosterDistinctPair ν, (m z.val.2) ⁻¹' Set.range (m z.val.1)) ↔ _
  constructor
  · intro hx0 a b hab hc
    let z : RosterDistinctPair ν := ⟨(a, b), hab⟩
    exact hx0 (Set.mem_iUnion.mpr ⟨z, ⟨x, hc⟩⟩)
  · intro hgood hbad
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hbad
    obtain ⟨y, hy⟩ := hz
    have hxy : y = x := (hm z.val.1 y).symm.trans
      ((congrArg (fun w : ↥B => f w) hy).trans (hm z.val.2 x))
    exact hgood z.property ((congrArg (fun w : ↥S => m z.val.1 w) hxy).symm.trans hy)

variable {S E : Scheme.{u}} {ν : Type w} [Finite ν]
variable (m : ν → (S ⟶ E)) (hclosed : ∀ a, IsClosedImmersion (m a))

def closedSectionRosterGoodOpen : S.Opens :=
  ⟨(rosterCollisionSet m)ᶜ, (rosterCollisionSet_isClosed m hclosed).isOpen_compl⟩

theorem mem_closedSectionRosterGoodOpen_iff (f : E ⟶ S)
    (hsect : ∀ a, m a ≫ f = 𝟙 S) (x : ↥S) :
    x ∈ closedSectionRosterGoodOpen m hclosed ↔ Pairwise (fun a b : ν => m a x ≠ m b x) :=
  not_mem_rosterCollisionSet_iff m f hsect x

theorem exists_principal_closedSectionRosterGoodOpen [IsAffine S] (f : E ⟶ S)
    (hsect : ∀ a, m a ≫ f = 𝟙 S) (s₀ : ↥S)
    (h₀ : Pairwise (fun a b : ν => m a s₀ ≠ m b s₀)) :
    ∃ d : Γ(S, ⊤), s₀ ∈ S.basicOpen d ∧ S.basicOpen d ≤ closedSectionRosterGoodOpen m hclosed := by
  let U : S.Opens := closedSectionRosterGoodOpen m hclosed
  have hs : s₀ ∈ U := (mem_closedSectionRosterGoodOpen_iff m hclosed f hsect s₀).mpr h₀
  obtain ⟨D, ⟨d, rfl⟩, hD, hle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen S)) hs
  exact ⟨d, hD, hle⟩

end
end BiranII.ClosedSectionRosterGoodOpen
