import EPIPaperISexticOriginalCobleDVRWholeOldFibre
import EPIPaperICobleSecondNativeReesFlatTransition
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Flat.Localization

/-! Original first family on the actual generic affine plane: the true ten
DVR sections become the same ten distinct ordered marks over Frac(K[[τ]]).
The genuine original left Rees arm commutes with this flat change, with
the literal coefficient maps, not a new chosen ten-point configuration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center centralMarks)
open EPIPaperI.OriginalMarkedHasseLattice (mapArcMarks)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (K : Type u) [Field K]
abbrev OriginalCobleDVRGenericField := FractionRing (PowerSeries K)
private abbrev L := OriginalCobleDVRGenericField K
private abbrev f : PowerSeries K →+* L K := algebraMap _ _
abbrev originalCobleDVRGenericAffineCoefficient : Plane K →+* MvPolynomial (Fin 2) (L K) :=
  MvPolynomial.map (f K)

theorem originalCobleDVRGenericAffineCoefficient_flat :
    Module.Flat (Plane K) (MvPolynomial (Fin 2) (L K)) := by
  let S := (nonZeroDivisors (PowerSeries K)).map (MvPolynomial.C (σ := Fin 2))
  let _ : IsLocalization S (MvPolynomial (Fin 2) (L K)) :=
    MvPolynomial.isLocalization (nonZeroDivisors (PowerSeries K)) (L K)
  exact IsLocalization.flat (MvPolynomial (Fin 2) (L K)) S

theorem originalCobleDVRGenericAffineCoefficient_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : L K →+* MvPolynomial (Fin 2) (L K))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : PowerSeries K →+* Plane K)))
      (Spec.map (CommRingCat.ofHom (f K))) := by
  let _ : Algebra.IsPushout (PowerSeries K) (Plane K) (L K) (MvPolynomial (Fin 2) (L K)) :=
    inferInstance
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (PowerSeries K) (Plane K) (L K) (MvPolynomial (Fin 2) (L K)))

variable [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
abbrev originalCobleDVRGenericMarks : Fin 10 → L K × L K :=
  mapArcMarks (f K) (originalCobleDVRMarkedArc K v)

theorem originalCobleDVRGenericMarks_injective :
    Function.Injective (originalCobleDVRGenericMarks K v) := by
  intro i j h
  have hf : Function.Injective (f K) := IsFractionRing.injective (PowerSeries K) (L K)
  have hq : originalCobleDVRMarkedArc K v i = originalCobleDVRMarkedArc K v j :=
    Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  exact originalCobleDVRMarkedArc_central_injective K v
    (congrArg (fun a : PowerSeries K × PowerSeries K =>
      (PowerSeries.constantCoeff a.1, PowerSeries.constantCoeff a.2)) hq)

abbrev originalCobleDVRGenericMarkedCenter : Ideal (MvPolynomial (Fin 2) (L K)) :=
  EPI.MarkedCenter.center (originalCobleDVRGenericMarks K v)

theorem originalCobleDVRGenericMarkedCenter_eq :
    (center (originalCobleDVRMarkedArc K v)).map (originalCobleDVRGenericAffineCoefficient K) =
      originalCobleDVRGenericMarkedCenter K v :=
  EPIPaperI.CriticalActualRelativeTenMarkCenter.center_map_same_roster (f K)
    (originalCobleDVRMarkedArc K v) (originalCobleDVRMarkedArc_central_injective K v)
      (originalCobleDVRGenericMarks_injective K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
