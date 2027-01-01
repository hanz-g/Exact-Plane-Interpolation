import EPIPaperISexticOriginalCobleOldLeftSeparatorCover

/-! Public comparison for the original old-left Rees projection and the base separator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)

theorem originalCobleOldLeft_proj_baseCut (s : Poly₂ K) :
    (πL K) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      Proj.basicOpen (reesAlgebra.grade (J K)) (algebraMap (Poly₂ K) (reesAlgebra (J K)) s) := by
  let G := reesAlgebra.grade (J K)
  let e := (reesAlgebra.gradeZeroEquiv (J K)).toRingHom
  let E : CommRingCat.of (Poly₂ K) ⟶ CommRingCat.of (G 0) :=
    @CommRingCat.ofHom (Poly₂ K) (G 0)
      (inferInstance : CommRing (Poly₂ K)) (inferInstance : CommRing (G 0)) e
  let a := Proj.toSpecZero G
  have h0 : ((e s : G 0) : reesAlgebra (J K)) = algebraMap (Poly₂ K) (reesAlgebra (J K)) s := by
    exact (congrArg (fun x : G 0 => (x : reesAlgebra (J K)))
      (reesAlgebra.gradeZeroEquiv_apply (J K) s)).trans
      (SetLike.GradeZero.coe_algebraMap G s)
  change (a ≫ Spec.map E) ⁻¹ᵁ PrimeSpectrum.basicOpen s = _
  calc
    _ = a ⁻¹ᵁ ((Spec.map E) ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
      Scheme.Hom.comp_preimage a (Spec.map E) (PrimeSpectrum.basicOpen s)
    _ = a ⁻¹ᵁ PrimeSpectrum.basicOpen (e s) :=
      congrArg (fun O => a ⁻¹ᵁ O) (SpecMap_preimage_basicOpen E s)
    _ = Proj.basicOpen G ((e s : G 0) : reesAlgebra (J K)) :=
      Proj.toSpecZero_preimage_basicOpen G (e s)
    _ = _ := congrArg (Proj.basicOpen G) h0

end EPIPaperISexticProj.E0AlgebraicSpecialization
