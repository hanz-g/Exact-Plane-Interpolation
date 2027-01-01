import EPIPaperISexticOriginalCobleWNamedBidegreeTensorIso

/-! The ACTUAL named tensor addition iso sends the literal local
pure frame, including every scalar and every actual smaller Euler
open, to the literal sum-degree named frame. Both signed horizontal
degrees and all nonnegative vertical degrees are retained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame EPI.SchemeNativeCoverFrameCocycle EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
private abbrev TF (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) := originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_tensor_pure_readback
    (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) (i : Cell.{u})
    (U : (W K v).Opens) (hU : U≤C K v p_z i) (a : Γ(W K v,U)) :
    (originalCobleWNamedBidegreeTensorIso K v p_z n q m r).hom.app U
      (a • pureSection (Dn K v p_z n q) (Dn K v p_z m r) U
        ((F K v p_z n q).on i U hU) ((F K v p_z m r).on i U hU)) =
      a • (F K v p_z (n+m) (q+r)).on i U hU := by
  let M := Dn K v p_z n q
  let N := Dn K v p_z m r
  let E := originalCobleWNamedBidegreeTensorIso K v p_z n q m r
  have hP : (TF K v p_z n q m r).on i U hU =
      pureSection M N U ((F K v p_z n q).on i U hU) ((F K v p_z m r).on i U hU) := by
    change (siteTensor M N).presheaf.map (homOfLE hU).op
      (pureSection M N (C K v p_z i) ((F K v p_z n q).frame i) ((F K v p_z m r).frame i)) = _
    exact pureSection_restrict M N (homOfLE hU) _ _
  have h := globalFrameIso_on_chart (TF K v p_z n q m r) (F K v p_z (n+m) (q+r))
    (lift_cover K v p_z) (original_Coble_W_named_bidegree_tensor_same_ambient_sections K v p_z n q m r)
    i U hU a
  exact (congrArg (fun s : Γ(siteTensor M N,U) => E.hom.app U (a • s)) hP.symm).trans h

end EPIPaperISexticProj.E0AlgebraicSpecialization
