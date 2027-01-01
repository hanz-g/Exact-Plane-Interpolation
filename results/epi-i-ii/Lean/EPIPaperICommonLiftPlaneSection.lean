import EPIPaperICommonLiftScalarRules

/-! Projective coordinates on an arbitrary inverse image, with the actual homogeneous section. -/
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

variable (g : X ⟶ PlaneProj R) (a : U ≤ g ⁻¹ᵁ face R 0)


def affineRing : Bin R →+* Γ(X,U) := (atOpen g a).comp (planeRing R).toRingHom

theorem front_value (F : planeGrading R d) :
    ((pullback g).obj (Twist R (d : ℤ))).presheaf.map U.leTop.op
      (g.pullbackSections (Twist R (d : ℤ)) ⊤ (originalAmbientFormsEquiv R d F)) =
        affineRing g a (Hartogs.value F) • ((coordinateFrame R 0 d).over g a).section₀ := by
  rw [restrict_pull g a,read_frame,LinearMap.map_smulₛₗ]
  rfl

theorem change_on (i : Fin 3) (b : U ≤ g ⁻¹ᵁ face R i) (d : ℕ) :
    ((coordinateFrame R i d).over g b).section₀ =
      atOpen g a (ratio R i) ^ d • ((coordinateFrame R 0 d).over g a).section₀ := by
  let V := face R 0 ⊓ face R i
  let p : V ⟶ face R 0 := homOfLE inf_le_left
  let q : V ⟶ face R i := homOfLE inf_le_right
  have u : U ≤ g ⁻¹ᵁ V := le_inf a b
  let L := g.pullbackSectionsLE (Twist R (d : ℤ)) V U u
  have z := congrArg L (change_plane i d p q)
  rw [L.map_smulₛₗ,map_pow,cut_before g u p a] at z
  exact (g.pullbackSectionsLE_map _ _ _ b q u _).symm.trans
    (z.trans (congrArg (_ • ·) (g.pullbackSectionsLE_map _ _ _ a p u _)))

end
end EPI.Incidence.Coble.TwoWeights.Lift
