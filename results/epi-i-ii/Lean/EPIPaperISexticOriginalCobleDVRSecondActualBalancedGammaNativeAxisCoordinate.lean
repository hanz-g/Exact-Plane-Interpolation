import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAYNativeStructureRead

/-! Read the true native binary coordinate on any actual centre affine
as the actual pullback of the denominator-chart ratio. This is the
uniform scalar bridge for all finite and reciprocal physical axis
patches; it preserves the original normalizing morphism and the
actual centre structure ring isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization Scheme.Modules
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev S := Proj (grade K)
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev W (U : (Y K).affineOpens) := (c K)⁻¹ᵁ U.val
private abbrev j (U : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) U

def originalCobleActualBalancedGammaBinaryAxisCoordinate (i : Fin 2) (T : (G K).Opens)
    (hT : T≤(E K)⁻¹ᵁ D K i) : Γ(G K,T) :=
  (E K).appLE (D K i) T hT
    (Proj.awayToSection (grade K) (MvPolynomial.X i)
      (TauCeti.MvPolynomial.awayXRatio (R := K) i i.rev))

theorem original_Coble_DVR_second_actual_conormal_native_binary_axis_coordinate
    (U : (Y K).affineOpens) (B : (S K).Opens)
    (hB : ⊤≤(j K U)⁻¹ᵁ B) (i : Fin 2) (hi : B≤D K i) :
    let hW : W K U≤(E K)⁻¹ᵁ B :=
      (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) U B).mp hB
    originalCobleDVRSecondActualConormalQuotientStructureRingIso K (v K) U
      (originalCobleDVRSecondAxisNativePolyRead K (v K) U B hB i hi Polynomial.X) =
      originalCobleActualBalancedGammaBinaryAxisCoordinate K i (W K U)
        (hW.trans ((E K).preimage_mono hi)) := by
  let hW := (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) U B).mp hB
  let a := Proj.awayToSection (grade K) (MvPolynomial.X i)
    (TauCeti.MvPolynomial.awayXRatio (R := K) i i.rev)
  let b := originalCobleGammaBinaryHomogeneousCoeff K i 1 (MvPolynomial.X i.rev)
    (MvPolynomial.isHomogeneous_X K i.rev) B hi
  have h₀ : b=(S K).presheaf.map (homOfLE hi).op a := rfl
  have h₁ : (E K).appLE B (W K U) hW b =
      (E K).appLE (D K i) (W K U) (hW.trans ((E K).preimage_mono hi)) a :=
    (congrArg ((E K).appLE B (W K U) hW).hom h₀).trans
      (ConcreteCategory.congr_hom ((E K).map_appLE hW (homOfLE hi).op) a)
  let g := originalCobleDVRSecondActualConormalAffineRingRead K (v K) U
  let x := originalCobleDVRSecondAxisNativePolyRead K (v K) U B hB i hi Polynomial.X
  apply original_Coble_DVR_second_actual_conormal_affine_read_injective K (v K) U
  exact (original_Coble_DVR_second_actual_conormal_affine_read_inverse K (v K) U x).trans
    ((originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient K (v K) U B hB i hi).trans
      ((original_Coble_DVR_second_actual_conormal_affine_binary_read K U B hW hB b).symm.trans
        (congrArg g h₁)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
