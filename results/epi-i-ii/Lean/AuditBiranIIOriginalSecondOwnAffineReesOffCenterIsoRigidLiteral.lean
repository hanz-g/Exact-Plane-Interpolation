import BiranIIOriginalSecondOwnAffineReesOffCenterIso

/-! Both rigid-chart proofs use the fixed physical presentation directly. -/
namespace BiranII.OriginalSecondOwnAffineReesOffCenterIso.RigidLiteral
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u

theorem literal_preimage_support_eq_zeroLocus
    (X : Scheme.{u}) (J : X.IdealSheafData) (V : X.affineOpens) :
    let B : CommRingCat.{u} := Γ(X, V.val)
    let j : Spec B ⟶ X := (show IsAffineOpen V.val from V.property).fromSpec
    j ⁻¹' (J.support : Set ↥X) = PrimeSpectrum.zeroLocus (J.ideal V : Set B) := by
  intro B j
  have hV : IsAffineOpen V.val := V.property
  have hRange : Set.range j = (V.val : Set ↥X) := hV.range_fromSpec
  have hZ : j ⁻¹' X.zeroLocus (U := V.val) (J.ideal V : Set B) =
      PrimeSpectrum.zeroLocus (J.ideal V : Set B) :=
    hV.fromSpec_preimage_zeroLocus (J.ideal V : Set B)
  ext z
  have hzV : j z ∈ V.val :=
    (congrArg (fun U : Set ↥X => j z ∈ U) hRange).mp ⟨z, rfl⟩
  change j z ∈ (J.support : Set ↥X) ↔
    z ∈ PrimeSpectrum.zeroLocus (J.ideal V : Set B)
  have hPoint : (j z ∈ X.zeroLocus (U := V.val) (J.ideal V : Set B)) =
      (z ∈ PrimeSpectrum.zeroLocus (J.ideal V : Set B)) :=
    congrArg (fun U : Set ↥(Spec B) => z ∈ U) hZ
  exact (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) (U := V) hzV).trans
    ⟨fun h => hPoint.mp h, fun h => hPoint.mpr h⟩

theorem literal_fixed_affine_rees_off_center_isIso
    (X : Scheme.{u}) (J : X.IdealSheafData) (V : X.affineOpens)
    (O : X.Opens)
    (hO : O ≤ ⟨(J.support : Set ↥X)ᶜ, J.support.isClosed.isOpen_compl⟩) :
    let B : CommRingCat.{u} := Γ(X, V.val)
    let j : Spec B ⟶ X := (show IsAffineOpen V.val from V.property).fromSpec
    IsIso ((Proj.toSpecCoeff (R := B) (grade (J.ideal V))) ∣_ (j ⁻¹ᵁ O)) := by
  intro B j
  have hZ : j ⁻¹' (J.support : Set ↥X) =
      PrimeSpectrum.zeroLocus (J.ideal V : Set B) :=
    literal_preimage_support_eq_zeroLocus X J V
  apply actual_affine_rees_restrict_isIso_of_disjoint_zero_locus (J.ideal V)
  apply Set.disjoint_left.mpr
  intro z hzO hzZ
  have hInO : j z ∈ O := hzO
  have hOut : j z ∉ (J.support : Set ↥X) := hO hInO
  apply hOut
  exact (congrArg (fun U : Set ↥(Spec B) => z ∈ U) hZ).mpr hzZ

end
end BiranII.OriginalSecondOwnAffineReesOffCenterIso.RigidLiteral
