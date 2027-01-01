import EPIPaperIScalarReducedTime

/-! The section splits the base map. On any nonempty chart of an integral total space its restriction remains injective. -/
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
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
variable (π : X ⟶ SpecOf R) (Q : SpecOf R ⟶ X)



theorem coeff_injective [IsIntegral X] (h : Q ≫ π = 𝟙 _) (V : X.Opens) [Nonempty V] :
    Function.Injective (openCoeff π V) := by
  intro a b e
  have t : openCoeff π ⊤ a = openCoeff π ⊤ b := by
    apply map_injective_of_isIntegral X V.leTop
    rw [openCoeff_restrict,openCoeff_restrict,e]
  exact (section_coeff Q π h Q.preimage_top.ge a).symm.trans
    ((congrArg (evalTrait Q Q.preimage_top.ge) t).trans (section_coeff Q π h Q.preimage_top.ge b))

theorem coeff_ideal (V : X.affineOpens) (t : R) :
    ((Hypersurface.principal t).comap π).ideal V = Ideal.span {openCoeff π V.val t} := by
  rw [Hypersurface.principal,BlowCenter.sheaf,comap_ofIdealTop,ofIdealTop_ideal,
    Ideal.map_map,Ideal.map_map,Ideal.map_span,Set.image_singleton]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
