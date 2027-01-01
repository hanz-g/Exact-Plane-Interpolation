import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap
import EPIActualNativeProjectedSignedRatioRefinement
import EPIActualNativeProjectedSignedRatioChartSection

/-! The true named model vertical unit has the exact projected
denominator-chart ratio on every physical refinement of its actual
Euler edge. This is the coefficient used by the actual native g-chart
ratio readback (finite order 0→1), no global Euler map assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i

private abbrev H (i j l : Fin 2) := C K v p_z i j ⊓ C K v p_z i l
private theorem hH (i j l : Fin 2) :
    H K v p_z i j l ≤ p_z ⁻¹ᵁ (Xo K j ⊓ Xo K l) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

theorem original_Coble_W_named_model_vertical_unit_physical_readback
    (i j l : Fin 2) (T : (W K v).Opens) (hT : T ≤ H K v p_z i j l) :
    ((W K v).homOfLE hT).appTop
      (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j l) : Γ((H K v p_z i j l).toScheme,⊤)) =
      T.topIso.inv (p_z.appLE (Xo K j) T (hT.trans ((hH K v p_z i j l).trans
        (p_z.preimage_mono inf_le_left)))
        (Proj.awayToSection (grade K) (MvPolynomial.X j) (TauCeti.MvPolynomial.awayXRatio (R := K) j l))) := by
  let U := Xo K j ⊓ Xo K l
  let V := H K v p_z i j l
  let hV := hH K v p_z i j l
  have hr := native_projected_signed_ratio_top_restrict (grade K) p_z (hf K j) (hf K l)
    U inf_le_left inf_le_right V T hV hT
  have hv := congrArg (fun z : (Γ(T.toScheme,⊤))ˣ => (↑z : Γ(T.toScheme,⊤))) hr
  change ((W K v).homOfLE hT).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j l) : Γ(V.toScheme,⊤)) =
      (↑(nativeProjectedSignedRatioAtTop (grade K) p_z (hf K j) (hf K l)
        U inf_le_left inf_le_right T (hT.trans hV)) : Γ(T.toScheme,⊤)) at hv
  exact hv.trans (native_projected_signed_ratio_top_coe_chart_section (grade K) p_z (hf K j)
    (hf K l) U inf_le_left inf_le_right T (hT.trans hV))

end EPIPaperISexticProj.E0AlgebraicSpecialization
