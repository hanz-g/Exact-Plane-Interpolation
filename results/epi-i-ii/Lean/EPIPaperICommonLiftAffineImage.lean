import EPIPaperICommonLiftInfinityTest

/-! The ring map on the image of a radial chart is the literal evaluation of the two affine plane variables. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}

variable {X Y Z : Scheme.{u}} {U V : X.Opens} {O P : Y.Opens}

open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
variable {S : Type u} [CommRing S]
  (l : SpecOf S ⟶ X) [IsOpenImmersion l]


theorem coord_injective : Function.Injective (atOpen l (full l)) := by
  have q : l.appLE (locus l).val ⊤ (full l) = (l.appIso ⊤).hom :=
    (l.appIso_hom' ⊤).symm
  unfold atOpen
  rw [q]
  exact (ConcreteCategory.bijective_of_isIso _).injective

theorem test_value (φ : Bin R →+* S)
    (u : ⊤ ≤ affineTest φ ⁻¹ᵁ face R 0) (p : Bin R) :
    atOpen (affineTest φ) u (planeRing R p) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv (φ p) := by
  let g := Spec.map (CommRingCat.ofHom φ)
  have t : atOpen (front R) (top_le_xZeroParameterization_preimage R)
      (planeRing R p) = (Scheme.ΓSpecIso (CommRingCat.of (Bin R))).inv p := front_coeff p
  rw [← at_comp g (front R) le_top (top_le_xZeroParameterization_preimage R) u,t]
  exact (ConcreteCategory.congr_hom g.appLE_eq_app _).trans (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm p)

theorem image_open (m : X ⟶ Y) (k : ⊤ ≤ (l ≫ m) ⁻¹ᵁ O) :
    (locus l).val ≤ m ⁻¹ᵁ O := by
  rintro _ ⟨x,_,rfl⟩
  exact k (show x ∈ (⊤ : (SpecOf S).Opens) from trivial)

theorem affine_value (g : X ⟶ PlaneProj R) (φ : Bin R →+* S)
    (e : l ≫ g = affineTest φ) (a : (locus l).val ≤ g ⁻¹ᵁ face R 0) (p : Bin R) :
    affineRing g a p = writeRing l (φ p) := by
  have k : ⊤ ≤ (l ≫ g) ⁻¹ᵁ face R 0 :=
    fun _ hx => a (full l hx)
  have z : ⊤ ≤ affineTest φ ⁻¹ᵁ face R 0 := e ▸ k
  apply coord_injective l
  exact (at_comp l g (full l) a k _).trans ((at_same e k z _).trans
    ((test_value φ z p).trans (write_read l (φ p)).symm))

end
end EPI.Incidence.Coble.TwoWeights.Lift
