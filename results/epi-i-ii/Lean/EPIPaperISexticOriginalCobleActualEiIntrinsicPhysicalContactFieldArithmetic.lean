import EPIPaperISexticOriginalCobleActualEiIntrinsicGlobalPhysicalSymbolLocalReadback
import EPIPaperISexticOriginalCobleActualEiIntrinsicGlobalPhysicalSymbolBothContacts

/-! The field calculation of the original old-component calibration,
    separated from all prescribed-chart geometry. Fix the actual Dg
    coefficient, actual target scalar and actual global chosen symbol.
    The ring equality and the target/normal field readings are the
    already proved local inputs, not new geometric assumptions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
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
private abbrev W (i : Fin 10) (d t : ℕ) (r : Bool→FC K i d t) (b : Bool) :
    (E K i).Opens := V K i d t (r b)
/-- The literal actual residue used in the local readback, now available to separate thin field
consumers. -/
abbrev actualOriginalEiIntrinsicChartResidue
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (k : Fin (t/2+1)) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  originalCobleActualEiWeightedResidueRead K (v K) i r.chart (Dg.coeff r k.val)

/-- Exactly the same target frame scalar of the same extending data.
    No local target rechoice. -/
abbrev actualOriginalEiIntrinsicChartTarget
    (i : Fin 10) (d t : ℕ)
    (e : OriginalCobleEiPhysicalExtendingCalibrationData K i d t) (r : FC K i d t) :
    Γ(E K i,V K i d t r) :=
  let eB := originalCobleActualEiCalibratedExtendingTargetIso K i d
    e.targetOld e.sexticIso e.planeFactor e.plane_over
  eB.hom.app (V K i d t r)
    (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K i)).obj (BS K d))
      (V K i d t r) (pullbackOpenFrame (f K i) r.chart.A.val (BS K d) r.targetFrame))
private abbrev rho (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (k : Fin (t/2+1)) (r : Bool→FC K i d t) (b : Bool) :=
  actualOriginalEiIntrinsicChartResidue K i d t m Dg k (r b)
private abbrev s (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m) (r : Bool→FC K i d t) (b : Bool) :=
  actualOriginalEiIntrinsicChartTarget K i d t Dg.extending (r b)
private abbrev η (i : Fin 10) (d t : ℕ) (r : Bool→FC K i d t)
    (hV : ∀ b, (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ W K i d t r b)
    (b : Bool) : Γ(E K i,W K i d t r b)→+*K :=
  actualFieldPointOpenCoeff (pt K b i) (W K i d t r b) (hV b)

theorem actual_original_Ei_intrinsic_contact_field_calibration_from_local_readback
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (k : Fin (t/2+1)) (r : Bool→FC K i d t)
    (hV : ∀ b, (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ W K i d t r b)
    (b : Bool) (n : Γ(E K i,W K i d t r b))
    (hC : rho K i d t m Dg k r b * (s K i d t m Dg r b * n^k.val) =
      (E K i).presheaf.map (W K i d t r b).leTop.op
        (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val)
    (hs : η K i d t r hV b (s K i d t m Dg r b)=ell K d*((H K b i)^6)^(d/6))
    (hn : η K i d t r hV b n=((H K b i)^6*(CValue K F b)^2)⁻¹) :
    (originalOldFibreSpecCoefficient (pt K false i)).hom
      (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val =
      ell K d*((H K b i)^6)^(d/6)*(((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val*
        η K i d t r hV b (rho K i d t m Dg k r b) := by
  let c := (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val
  have hTrace := actual_original_Ei_intrinsic_global_physical_symbol_scalar_both_contacts
    K i d t m Dg F k (W K i d t r) hV b
  calc
    _ = η K i d t r hV b ((E K i).presheaf.map (W K i d t r b).leTop.op c) := hTrace.symm
    _ = η K i d t r hV b (rho K i d t m Dg k r b*(s K i d t m Dg r b*n^k.val)) := congrArg (η K i d t r hV b) hC.symm
    _ = η K i d t r hV b (rho K i d t m Dg k r b) *
        (ell K d*((H K b i)^6)^(d/6)*(((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val) := by
      simp only [map_mul,map_pow,hs,hn]
    _ = _ := mul_comm _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
