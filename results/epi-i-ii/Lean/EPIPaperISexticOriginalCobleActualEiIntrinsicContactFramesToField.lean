import EPIPaperISexticOriginalCobleActualEiIntrinsicPhysicalContactFieldArithmetic

/-! Calibrate ONE contact on ONE actual native framed chart.
    The proof no longer binds a family of charts or simultaneous
    contact-open membership. The actual common global scalar is
    read at this contact, using the top open at the other contact
    only to invoke the already verified two-contact trace. The
    source/normal frame predicates are named exact original types.
    The actual local ring relation is proved by LocalReadback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open EPI.ActualOpenDualFrame EPI.ActualFieldPointRestrictScalar
open EPI.ActualAffineRefinementCoefficientNaturality
open Stage18PairNative
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev pt (b : Bool) (i : Fin 10) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) :=
  originalCobleEulerAllBranchParameter K (b,originalCobleFinTenOrder i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev CValue {i : Fin 10} (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (b : Bool) :=
  F.κ*(originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i)/(H K b i)^3
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N₂ := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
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
private abbrev rho (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (k : Fin (t/2+1)) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  actualOriginalEiIntrinsicChartResidue K i d t m Dg k r
private abbrev s (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  actualOriginalEiIntrinsicChartTarget K i d t Dg.extending r
private abbrev η (i : Fin 10) (d t : ℕ) (b : Bool) (r : FC K i d t)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t r) :
    Γ(E K i,V K i d t r)→+*K :=
  actualFieldPointOpenCoeff (pt K b i) (V K i d t r) hV
/-- The exact existing source-radius condition on a native chart,
    with the globally fixed extending comparison. -/
abbrev ActualOriginalEiIntrinsicSourceChartCondition
    (i : Fin 10) (d t : ℕ)
    (e : OriginalCobleEiPhysicalExtendingCalibrationData K i d t) (r : FC K i d t) : Prop :=
  ((Scheme.Modules.pullback (f K i)).mapIso e.sourceIso).hom.app (V K i d t r)
    (ambientCompatibleFrameSection (originalCobleExtendingWeightedNativeSourceOnEi K (v K) i t)
      (V K i d t r) (sourceFrame K i d t r)) =
    ambientCompatibleFrameSection (SR K i t) (V K i d t r) (radiusFrame K i d t r t)

/-- The exact normal-frame condition with the one cubic calibration. -/
abbrev ActualOriginalEiIntrinsicNormalChartCondition
    (i : Fin 10) (d t : ℕ)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (r : FC K i d t) (n : Γ(E K i,V K i d t r)) : Prop :=
  (originalCobleActualEiCalibratedWeightOneIso K (v K) i F.eNorm F.radiusIso).hom.app
    (V K i d t r) (ambientCompatibleFrameSection (TN K i) (V K i d t r) (normalFrame K i d t r)) =
    n • ambientCompatibleFrameSection (SR K i 2) (V K i d t r) (radiusFrame K i d t r 2)


theorem actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_frames
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (k : Fin (t/2+1)) (b : Bool) (r : FC K i d t)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t r)
    (n : Γ(E K i,V K i d t r))
    (hA : ActualOriginalEiIntrinsicSourceChartCondition K i d t Dg.extending r)
    (hN : ActualOriginalEiIntrinsicNormalChartCondition K i d t F r n)
    (hs : η K i d t b r hV (s K i d t m Dg r)=ell K d*((H K b i)^6)^(d/6))
    (hn : η K i d t b r hV n=((H K b i)^6*(CValue K F b)^2)⁻¹) :
    (originalOldFibreSpecCoefficient (pt K false i)).hom
      (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val =
      ell K d*((H K b i)^6)^(d/6)*(((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val*
        η K i d t b r hV (rho K i d t m Dg k r) := by
  let c : Γ(E K i,⊤) := (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val
  have hC : rho K i d t m Dg k r * (s K i d t m Dg r * n^k.val) =
      (E K i).presheaf.map (V K i d t r).leTop.op c :=
    actual_original_Ei_intrinsic_global_physical_symbol_local_readback K i d t m Dg F k r n hA hN
  have hTrace : η K i d t b r hV ((E K i).presheaf.map (V K i d t r).leTop.op c) =
      (originalOldFibreSpecCoefficient (pt K false i)).hom c := by
    cases b
    · let U : Bool→(E K i).Opens := fun x => match x with
        | false => V K i d t r
        | true => ⊤
      have hU (x : Bool) : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K x i)⁻¹ᵁ U x := by
        cases x
        · exact hV
        · exact le_rfl
      exact actual_original_Ei_intrinsic_global_physical_symbol_scalar_both_contacts
        K i d t m Dg F k U hU false
    · let U : Bool→(E K i).Opens := fun x => match x with
        | false => ⊤
        | true => V K i d t r
      have hU (x : Bool) : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K x i)⁻¹ᵁ U x := by
        cases x
        · exact le_rfl
        · exact hV
      exact actual_original_Ei_intrinsic_global_physical_symbol_scalar_both_contacts
        K i d t m Dg F k U hU true
  calc
    _ = η K i d t b r hV ((E K i).presheaf.map (V K i d t r).leTop.op c) := hTrace.symm
    _ = η K i d t b r hV (rho K i d t m Dg k r*(s K i d t m Dg r*n^k.val)) :=
      congrArg (η K i d t b r hV) hC.symm
    _ = η K i d t b r hV (rho K i d t m Dg k r) *
        (ell K d*((H K b i)^6)^(d/6)*(((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val) := by
      simp only [map_mul,map_pow,hs,hn]
    _ = _ := mul_comm _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
