import EPIActualSurfaceScalars
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-! Coefficient change on forms and sections under the same twist isomorphism. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalOriginalProjectiveGlobalForms
open ProjectiveMarks BlowCenter BlowBase Bridge
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {n : ℕ}

def mapped (F : planeGrading R n) : planeGrading S n :=
  ⟨PlaneBase.coeff σ 2 F,Graded.map_mem (PlaneBase.coeff σ 2) F.property⟩

def planeTwistIso (n : ℕ) : (pullback (planeMap σ)).obj (Twist R (n : ℤ)) ≅ Twist S (n : ℤ) := by
  have i := Proj.isIso_pullbackTwistingSheafMap (PlaneBase.coeff σ 2)
    (PlaneBase.admissible σ 2) (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) R)
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
    (original_coordinate_opens_cover R) n
  exact @asIso _ _ _ _ _ i

theorem planeTwistIso_app (F : planeGrading R n) :
    (planeTwistIso σ n).hom.app ⊤ (pullTop (planeMap σ) _ (originalAmbientFormsEquiv R n F)) =
      originalAmbientFormsEquiv S n (mapped σ F) := by
  exact (Proj.pullbackTwistingSheafMap_app_pullbackSections (PlaneBase.coeff σ 2)
    (PlaneBase.admissible σ 2) n ⊤ (originalAmbientFormsEquiv R n F)).trans
      (Proj.comap_toTwistingSheaf (PlaneBase.coeff σ 2)
        (PlaneBase.admissible σ 2) (V := ⊤) (U := ⊤) Set.Subset.rfl (n := (n : ℤ)) rfl F)

end
end EPI.Incidence.Coble.Hartogs
