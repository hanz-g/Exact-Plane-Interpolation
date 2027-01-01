import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPureReadback

/-! Literal pure sum-frame value, scalar one only, for the already
verified actual named tensor-addition iso. No recursive powers or
simp on the actual W frame carriers. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_tensor_pure_one_value
    (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) (i : Cell.{u})
    (U : (W K v).Opens) (hU : U≤C K v p_z i) :
    (originalCobleWNamedBidegreeTensorIso K v p_z n q m r).hom.app U
      (pureSection (Dn K v p_z n q) (Dn K v p_z m r) U
        ((F K v p_z n q).on i U hU) ((F K v p_z m r).on i U hU)) =
      (F K v p_z (n+m) (q+r)).on i U hU := by
  let M := Dn K v p_z n q
  let N := Dn K v p_z m r
  let E := originalCobleWNamedBidegreeTensorIso K v p_z n q m r
  let s := pureSection M N U ((F K v p_z n q).on i U hU) ((F K v p_z m r).on i U hU)
  have h := original_Coble_W_named_bidegree_tensor_pure_readback K v p_z n q m r i U hU 1
  exact (congrArg (E.hom.app U).hom (one_smul (Γ(W K v,U)) s).symm).trans
    (h.trans (one_smul _ _))
end EPIPaperISexticProj.E0AlgebraicSpecialization
