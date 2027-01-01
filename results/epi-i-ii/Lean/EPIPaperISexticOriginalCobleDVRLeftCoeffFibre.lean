import EPIPaperISexticOriginalCobleDVRReesCartesianCut
import EPIPaperISexticOriginalCobleDVRAffinePlaneCut

/-! The actual old left Coble arm is the closed fibre over Spec K→Spec R,
by pasting the same native affine base square with its native Rees square. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open CategoryTheory AlgebraicGeometry
open EPIPaperI.CriticalActualRelativeTenMarkCenter BiranII
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K

theorem originalCobleDVRMarkedProjCut_coeff_fibre :
    IsPullback (originalCobleDVRMarkedProjCut K v)
      (reesProjToBaseSpec J₀ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)))
      (reesProjToBaseSpec J ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : PowerSeries K →+* Plane K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))) :=
  (originalCobleDVRMarkedProjCut_closed_base_cartesian K v).paste_vert
    (originalCobleDVRAffinePlaneCut_cartesian K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
