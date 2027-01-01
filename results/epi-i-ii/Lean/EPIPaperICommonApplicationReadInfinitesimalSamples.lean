import EPIPaperICommonApplicationActualOldCubicConditions

/-! Binary forms in the first patch at any infinitesimal point, without passing to the residue field. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)

open EPI.Incidence.Marked (FieldOfDefinition point)
open Branch
attribute [local instance] oldProjectiveOver
variable (e : FieldOfDefinition →+* K)
local notation "P₀" => space K 1

open EPI.Elliptic.MarkedCubic (oldJet)


def binarySample {S : Type u} [CommRing S] (φ : K →+* S) (x : S) : SpecOf S ⟶ P₀ :=
  ofRing (eval₂Hom φ ![x]) ≫ inclusion K 0

theorem in_binary_patch {S : Type u} [CommRing S] (φ : K →+* S) (x : S) :
    ⊤ ≤ (binarySample φ x) ⁻¹ᵁ patch 0 := by
  unfold binarySample
  rw [Scheme.Hom.comp_preimage]
  have h : (inclusion K (0 : Fin 2)) ⁻¹ᵁ patch 0 = ⊤ := by
    unfold patch
    rw [← ProjCoordinates.inclusion_range]
    exact (inclusion K (0 : Fin 2)).preimage_opensRange
  rw [h,Scheme.Hom.preimage_top]

theorem read_binary_sample {S : Type u} [CommRing S] (φ : K →+* S) (x : S)
    (F : BinaryForm K d) :
    evalTrait (binarySample φ x) (in_binary_patch φ x) ((binaryChart K 0 d).read (form F)) =
      eval₂Hom φ ![1,x] F.val := by
  have q : (eval₂Hom φ ![x]).comp (ProjCoordinates.dehom K (0 : Fin 2)).toRingHom =
      eval₂Hom φ ![1,x] := by
    ext j
    · change eval₂Hom φ ![x] (ProjCoordinates.dehom K 0 (C j)) = eval₂Hom φ ![1,x] (C j)
      rw [show ProjCoordinates.dehom K (0 : Fin 2) (C j) = C j from
        (ProjCoordinates.dehom K (0 : Fin 2)).commutes j,eval₂Hom_C,eval₂Hom_C]
    · change eval₂Hom φ ![x] (ProjCoordinates.dehom K 0 (X j)) = eval₂Hom φ ![1,x] (X j)
      rw [ProjCoordinates.dehom_X,eval₂Hom_X']
      fin_cases j <;> simp [ProjCoordinates.pivot]
      change eval₂ φ ![x] (MvPolynomial.X (0:Fin 1)) = x
      simp
  exact (read_on_standard _ _ _ _).trans (DFunLike.congr_fun q F.val)

end
end EPI.Incidence.Coble.TwoWeights.Applications
