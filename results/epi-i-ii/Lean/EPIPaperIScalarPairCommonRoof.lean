import EPIPaperIScalarPairNeighbourhood

/-! A common roof with an open map to an affine model gives one affine chart on a closed subscheme for a prescribed pair. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

variable {X Y Z : Scheme.{u}} {U V : X.Opens}
variable {D : Scheme.{u}} (p : D ⟶ Y) (q : D ⟶ Z) (i : X ⟶ Y)
  [IsOpenImmersion p] [IsOpenImmersion q] [IsAffine Z] [IsClosedImmersion i]



include q in
theorem roof_pair {x y : X} (hx : i x ∈ p.opensRange) (hy : i y ∈ p.opensRange)
    (xV : x ∈ V) (yV : y ∈ V) :
    ∃ A : X.affineOpens, A.val ≤ V ∧ x ∈ A.val ∧ y ∈ A.val ∧
      ∃ l : A.val.toScheme ⟶ D, l ≫ p = A.val.ι ≫ i := by
  obtain ⟨S,hS,h⟩ := i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let O : Y.Opens := ⟨S,hS⟩
  have eq : i ⁻¹ᵁ O = V := SetLike.coe_injective h
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have ma : p a ∈ O := by rw [ha]; show x ∈ i ⁻¹ᵁ O; rwa [eq]
  have mb : p b ∈ O := by rw [hb]; show y ∈ i ⁻¹ᵁ O; rwa [eq]
  let T := q ''ᵁ (p ⁻¹ᵁ O)
  have ta : q a ∈ T := ⟨a,ma,rfl⟩
  have tb : q b ∈ T := ⟨b,mb,rfl⟩
  obtain ⟨A,hA,d,e,f⟩ := inside_pair (isAffineOpen_top Z) (Opens.mem_top _) (Opens.mem_top _) ta tb
  let H := p ''ᵁ (q ⁻¹ᵁ A)
  have hH : IsAffineOpen H :=
    (hA.preimage_of_isOpenImmersion q (d.trans (q.image_le_opensRange _))).image_of_isOpenImmersion p
  have sub : q ⁻¹ᵁ A ≤ p ⁻¹ᵁ O := by
    rw [← q.preimage_image_eq (p ⁻¹ᵁ O)]
    exact fun _ ht => d ht
  have r : H ≤ O := (p.image_mono sub).trans (p.image_preimage_le O)
  let L := i ⁻¹ᵁ H
  have R : Set.range (L.ι ≫ i) ⊆ Set.range p := by
    rintro _ ⟨z,rfl⟩
    exact p.image_le_opensRange _ (show i (L.ι z) ∈ H from z.property)
  refine ⟨⟨L,hH.preimage i⟩,?_,⟨a,e,ha⟩,⟨b,f,hb⟩,
    IsOpenImmersion.lift p _ R,IsOpenImmersion.lift_fac p _ R⟩
  rw [← eq]
  exact fun _ hz => r hz

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
