import EPIPaperISexticOriginalCobleActualEiIntrinsicGlobalPhysicalSymbolScalar

/-! Specialize the already chosen ONE actual global scalar to the exact
    coefficient and the exact extending-target frame of the SAME global
    data. The original all-chart symbol readback supplies the coefficient
    premise, and the target-frame equality is definitional. Only the actual
    native source radius and old normal frame equalities are consumed here;
    both have independent physical providers. No W-polynomial ratio or
    branch series coefficient is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualNativeHomGlobalIsoScalar
open Stage18PairNative
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N₂ := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev W (i : Fin 10) (d t : ℕ) (r : FC K i d t) := V K i d t r
private abbrev SR (i : Fin 10) (l : ℕ) := (Scheme.Modules.pullback (f K i)).obj ((J₂ K)^l).sheaf
private abbrev TN (i : Fin 10) := (Scheme.Modules.pullback (f K i)).obj (N₂ K).sheaf
private abbrev sourceFrame (i : Fin 10) (d t : ℕ) (r : FC K i d t) :=
  originalCobleActualEiWeightedNativeSourceFrame K (v K) i t r.chart r.sourceFrame
private abbrev radiusFrame (i : Fin 10) (d t : ℕ) (r : FC K i d t) (l : ℕ) :=
  pullbackOpenFrame (f K i) r.chart.A.val ((J₂ K)^l).sheaf
    (originalCobleActualEiRadiusPowerFrame K (v K) i r.chart l)
private abbrev normalFrame (i : Fin 10) (d t : ℕ) (r : FC K i d t) :=
  pullbackOpenFrame (f K i) r.chart.A.val (N₂ K).sheaf
    (generatorOpenIso (N₂ K) r.chart.A r.chart.oldEquation r.chart.old_regular.left
      r.chart.old_ideal r.chart.A.val le_rfl)
private abbrev calibratedTarget (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (G : OriginalCobleEiPhysicalPairGlobalData K i d t m) (r : FC K i d t) :
    Γ(E K i,W K i d t r) :=
  let e := G.extending
  let eB := originalCobleActualEiCalibratedExtendingTargetIso K i d
    e.targetOld e.sexticIso e.planeFactor e.plane_over
  eB.hom.app (W K i d t r)
    (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K i)).obj (BS K d))
      (W K i d t r) (pullbackOpenFrame (f K i) r.chart.A.val (BS K d) r.targetFrame))
private abbrev rho (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (G : OriginalCobleEiPhysicalPairGlobalData K i d t m) (k : Fin (t/2+1))
    (r : FC K i d t) : Γ(E K i,W K i d t r) :=
  originalCobleActualEiWeightedResidueRead K (v K) i r.chart (G.coeff r k.val)

theorem actual_original_Ei_intrinsic_global_physical_symbol_local_readback
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (G : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (k : Fin (t/2+1)) (r : FC K i d t) (n : Γ(E K i,W K i d t r))
    (hA : ((Scheme.Modules.pullback (f K i)).mapIso G.extending.sourceIso).hom.app (W K i d t r)
      (ambientCompatibleFrameSection (originalCobleExtendingWeightedNativeSourceOnEi K (v K) i t)
        (W K i d t r) (sourceFrame K i d t r)) =
      ambientCompatibleFrameSection (SR K i t) (W K i d t r) (radiusFrame K i d t r t))
    (hN : (originalCobleActualEiCalibratedWeightOneIso K (v K) i F.eNorm F.radiusIso).hom.app
      (W K i d t r) (ambientCompatibleFrameSection (TN K i) (W K i d t r) (normalFrame K i d t r)) =
      n • ambientCompatibleFrameSection (SR K i 2) (W K i d t r) (radiusFrame K i d t r 2)) :
    rho K i d t m G k r * (calibratedTarget K i d t m G r * n^k.val) =
      (E K i).presheaf.map (W K i d t r).leTop.op
        (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m G F k).val :=
  (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m G F k).property
    r.chart r.sourceFrame r.targetFrame (rho K i d t m G k r)
    (calibratedTarget K i d t m G r) n hA rfl hN (G.symbol_readback k r)

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
