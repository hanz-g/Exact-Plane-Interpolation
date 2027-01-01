import EPIPaperISexticOriginalCobleWNamedBidegreeTensorIso
import EPIPaperISexticOriginalCobleWNamedBidegreeZeroUnit

/-! A CHOSEN zero-degree unit comparison, normalized on the literal
named Euler frames. Unlike an arbitrary unit-line isomorphism this
sends the actual structural unit section to the actual named O(0,0)
generator on every smaller open. The named edge powers are exactly
zero, hence their scalars exactly one. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
private abbrev O : (W K v).Modules := SheafOfModules.unit (W K v).ringCatSheaf
private def unitCover : NativeCoverFrames (C K v p_z) (O K v) where
  frame i := (1 : Γ(W K v,C K v p_z i))
  basis i U hU := by
    change Function.Bijective (fun r : Γ(W K v,U) =>
      r*((W K v).presheaf.map (homOfLE hU).op (1 : Γ(W K v,C K v p_z i))))
    have hOne : (W K v).presheaf.map (homOfLE hU).op (1 : Γ(W K v,C K v p_z i))=1 :=
      map_one (((W K v).presheaf.map (homOfLE hU).op).hom)
    rw [hOne]
    constructor
    · intro a b hab
      simpa only [mul_one] using hab
    · intro a
      exact ⟨a,mul_one a⟩

private theorem unitCover_on (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) :
    (unitCover K v p_z).on i U hU=(1 : Γ(W K v,U)) := by
  change (W K v).presheaf.map (homOfLE hU).op (1 : Γ(W K v,C K v p_z i))=1
  exact map_one (((W K v).presheaf.map (homOfLE hU).op).hom)

private theorem unitCover_pair (i j : Cell.{u}) :
    let U := C K v p_z i⊓C K v p_z j
    (unitCover K v p_z).on j U inf_le_right =
      (1 : Γ(W K v,U)) • (unitCover K v p_z).on i U inf_le_left := by
  dsimp only
  rw [unitCover_on,unitCover_on]
  change (1 : Γ(W K v,C K v p_z i⊓C K v p_z j))=1*1
  exact (one_mul (1 : Γ(W K v,C K v p_z i⊓C K v p_z j))).symm

private theorem zeroHorizontal (a a' l : Ax.{u}) :
    NativeCoverPairScalar (unitCover K v p_z) (F K v p_z 0 0) (a,l) (a',l) := by
  let U := C K v p_z (a,l)⊓C K v p_z (a',l)
  have hF : (F K v p_z 0 0).on (a',l) U inf_le_right =
      (1 : Γ(W K v,U)) • (F K v p_z 0 0).on (a,l) U inf_le_left := by
    simpa only [zpow_zero,Units.val_one,map_one] using
      (original_Coble_W_named_degree_horizontal_section_scalar K v p_z 0 0 a a' l)
  exact nativeCoverPairScalar_intro (unitCover K v p_z) (F K v p_z 0 0)
    (a,l) (a',l) 1 (unitCover_pair K v p_z (a,l) (a',l)) hF

private theorem zeroVertical (a k l : Ax.{u}) :
    NativeCoverPairScalar (unitCover K v p_z) (F K v p_z 0 0) (a,k) (a,l) := by
  let U := C K v p_z (a,k)⊓C K v p_z (a,l)
  have hF : (F K v p_z 0 0).on (a,l) U inf_le_right =
      (1 : Γ(W K v,U)) • (F K v p_z 0 0).on (a,k) U inf_le_left := by
    simpa only [pow_zero,Units.val_one,map_one] using
      (original_Coble_W_named_degree_vertical_section_scalar K v p_z 0 0 a k l)
  exact nativeCoverPairScalar_intro (unitCover K v p_z) (F K v p_z 0 0)
    (a,k) (a,l) 1 (unitCover_pair K v p_z (a,k) (a,l)) hF

private theorem zeroSame : SameNativeFrameTransitions (unitCover K v p_z) (F K v p_z 0 0) :=
  sameNativeFrameTransitions_of_rectangular_pair_scalars (unitCover K v p_z) (F K v p_z 0 0)
    (mixed K v p_z) (zeroVertical K v p_z) (zeroHorizontal K v p_z)

def originalCobleWNamedBidegreeZeroFrameIso : O K v ≅ Dn K v p_z 0 0 :=
  globalFrameIso (unitCover K v p_z) (F K v p_z 0 0) (lift_cover K v p_z) (zeroSame K v p_z)

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_zero_frame_readback
    (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) (a : Γ(W K v,U)) :
    (originalCobleWNamedBidegreeZeroFrameIso K v p_z).hom.app U (show Γ(O K v,U) from a) =
      a • (F K v p_z 0 0).on i U hU := by
  let E := originalCobleWNamedBidegreeZeroFrameIso K v p_z
  have ha : a • (unitCover K v p_z).on i U hU=(show Γ(O K v,U) from a) := by
    rw [unitCover_on]
    change a*1=a
    exact mul_one a
  exact (congrArg (E.hom.app U).hom ha.symm).trans
    (globalFrameIso_on_chart (unitCover K v p_z) (F K v p_z 0 0) (lift_cover K v p_z)
      (zeroSame K v p_z) i U hU a)

end EPIPaperISexticProj.E0AlgebraicSpecialization
