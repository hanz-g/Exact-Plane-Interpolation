import EPIPaperISexticOriginalCobleWNamedModelVerticalUnitPhysicalReadback
import EPIPaperISexticOriginalCobleDVRSecondWNativeLocalProjectedRatio

/-! Once the original native ordered overlap reads the exact actual
p_z chart coordinate, its smaller physical refinements have exactly
the named model vertical unit on the genuine canonical Euler edge.
Use literal topIso and section restriction, not a chosen new unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev T (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion


variable (p_z : W K v ⟶ Proj (grade K))
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_ratio_ordered_vertical_physical_refine
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (i j k : Fin 2)
    (h₀ : T K v U t s ≤ p_z ⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K v U t s).closed =
      (T K v U t s).topIso.inv (p_z.appLE (Xo K j) (T K v U t s) h₀ (coord K j k)))
    (S : (W K v).Opens) (l : S ≤ T K v U t s)
    (hS : S ≤ C K v p_z i j ⊓ C K v p_z i k) :
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    ((W K v).homOfLE l).appTop D.closed =
      ((W K v).homOfLE hS).appTop
        (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k) :
          Γ((C K v p_z i j ⊓ C K v p_z i k).toScheme,⊤)) := by
  let V := T K v U t s
  let z := p_z.appLE (Xo K j) V h₀ (coord K j k)
  let ρ := ((W K v).homOfLE l).appTop
  have hRead : ρ (V.topIso.inv z) = S.topIso.inv
      (p_z.appLE (Xo K j) S (l.trans h₀) (coord K j k)) :=
    (Scheme.homOfLE_appTop_topIso_inv l z).trans
      (congrArg S.topIso.inv.hom
        (ConcreteCategory.congr_hom (p_z.appLE_map h₀ (homOfLE l).op) (coord K j k)))
  exact (congrArg ρ.hom h).trans (hRead.trans
    (original_Coble_W_named_model_vertical_unit_physical_readback K v p_z i j k S hS).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
