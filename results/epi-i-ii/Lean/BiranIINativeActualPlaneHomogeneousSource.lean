import BiranIIOriginalSelectedPlaneHomogeneousSections

/-! Fix the actual k-linear homogeneous source once for the entire
marked roster: one actual plane isomorphism a and one actual module
iso eQ, with explicitly retained adjunction-unit generator value. -/
namespace BiranII.NativeActualPlaneHomogeneousSource
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIsoGroundGlobalSections BiranII.OriginalSelectedPlaneHomogeneousSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

def nativeActualPlaneHomogeneousSource
    (k : Type u) [Field k] (d : ℕ) {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (a : E ⟶ Proj (planeGrading k)) [IsIso a]
    (hGround : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    (Q : E.Modules) (eQ : (pullback a).obj (Proj.twistingSheaf (planeGrading k) (d : ℤ)) ≅ Q) :
    planeGrading k d ≃ₗ[k] Γ(Q,⊤) := by
  let P := Proj (planeGrading k)
  let L := Proj.twistingSheaf (planeGrading k) (d : ℤ)
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
  let _ : a.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  exact (actualOriginalFin3HomogeneousGroundSections k d).trans
    ((nativeActualIsoPullbackGroundSections k (asIso a) L).trans
      (nativeActualModuleIsoGroundSections k eQ))

theorem actual_native_plane_homogeneous_source_apply
    (k : Type u) [Field k] (d : ℕ) {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (a : E ⟶ Proj (planeGrading k)) [IsIso a]
    (hGround : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    (Q : E.Modules) (eQ : (pullback a).obj (Proj.twistingSheaf (planeGrading k) (d : ℤ)) ≅ Q)
    (F : planeGrading k d) :
    nativeActualPlaneHomogeneousSource k d a hGround Q eQ F =
      eQ.hom.app ⊤ (((pullbackPushforwardAdjunction a).unit.app
        (Proj.twistingSheaf (planeGrading k) (d : ℤ))).app ⊤
          (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F)) := rfl

end
end BiranII.NativeActualPlaneHomogeneousSource
