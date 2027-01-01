import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineCenter
import EPIPaperISexticOriginalCobleDVRFirstSelectedExceptionalRadius
import BiranIIAffineSubopenPrincipalRegular

/-! The physical unit cut lies on the actual first left Rees chart.
The same regular first exceptional generator restricts to that
affine cut, and its true plane projection stays in X₀. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev V (t : actualReesIndex (J K v)) (f : B K v t) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
private abbrev a (t : actualReesIndex (J K v)) := Proj.awayι (reesAlgebra.grade (J K v)) (d K v t)
  (originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)) Nat.zero_lt_one

theorem original_Coble_DVR_unit_cut_le_selected_chart
    (t : actualReesIndex (J K v)) (f : B K v t) : (V K v t f).val ≤ (U K v t).val := by
  let l := Spec.map (CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f)))
  let j := originalCobleDVRFirstLeft K v
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  have e : k = l ≫ (a K v t ≫ j) := rfl
  have ha : (a K v t).opensRange = Proj.basicOpen (reesAlgebra.grade (J K v)) (d K v t) :=
    Proj.opensRange_awayι (reesAlgebra.grade (J K v)) (d K v t)
      (originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)) Nat.zero_lt_one
  intro x hx
  rcases hx with ⟨z,_,hZ⟩
  let y := a K v t (l z)
  have hy : y ∈ Proj.basicOpen (reesAlgebra.grade (J K v)) (d K v t) :=
    ha ▸ (Scheme.Hom.mem_opensRange.mpr ⟨l z,rfl⟩)
  have hk : k z = j y :=
    (congrArg (fun h => h z) e).trans
      ((Scheme.Hom.comp_apply l (a K v t ≫ j) z).trans
        (Scheme.Hom.comp_apply (a K v t) j (l z)))
  exact ⟨y,hy,hk.symm.trans hZ⟩

theorem original_Coble_DVR_selected_chart_le_plane_Xzero
    (t : actualReesIndex (J K v)) :
    (U K v t).val ≤ (originalCobleDVRFirstProjection K v) ⁻¹ᵁ
      originalCobleDVRPlane_X₀Open K := by
  let j := originalCobleDVRFirstLeft K v
  let p := originalCobleDVRFirstProjection K v
  let g := originalCobleDVRLeftProjection K v
  let b := originalCobleDVRPlaneParameterization K
  have h : j ≫ p = g ≫ b := (originalCobleDVRFirstLeft_cartesian K v).w.symm
  intro x hx
  rcases hx with ⟨z,_,rfl⟩
  change p (j z) ∈ originalCobleDVRPlane_X₀Open K
  have hz : p (j z) = b (g z) :=
    (Scheme.Hom.comp_apply j p z).symm.trans
      ((congrArg (fun h => h z) h).trans (Scheme.Hom.comp_apply g b z))
  rw [hz]
  exact (congrArg (fun S : Set (originalCobleDVRPlane K) => b (g z) ∈ S)
    (originalCobleDVRPlaneParameterization_range K)).mp
      (Set.mem_range_self (g z))

theorem original_Coble_DVR_unit_cut_le_plane_Xzero
    (t : actualReesIndex (J K v)) (f : B K v t) :
    (V K v t f).val ≤ (originalCobleDVRFirstProjection K v) ⁻¹ᵁ
      originalCobleDVRPlane_X₀Open K :=
  (original_Coble_DVR_unit_cut_le_selected_chart K v t f).trans
    (original_Coble_DVR_selected_chart_le_plane_Xzero K v t)

theorem original_Coble_DVR_unit_cut_first_regular_radius
    (t : actualReesIndex (J K v)) (f : B K v t) :
    ∃ u : Γ(Y K v,(V K v t f).val), IsSMulRegular Γ(Y K v,(V K v t f).val) u ∧
      (originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal (V K v t f) = Ideal.span (Set.singleton u) := by
  obtain ⟨u,hr,hu⟩ := original_coble_first_selected_radius_regular_principal K v t (1 : Plane K) one_ne_zero
  let h := original_Coble_DVR_unit_cut_le_selected_chart K v t f
  let r := (Y K v).presheaf.map (homOfLE h).op
  have H := BiranII.AffineSubopenPrincipalRegular.affine_subopen_principal_regular
    (originalCobleDVRFirstMarkedExceptionalIdeal K v) (show V K v t f ≤ U K v t from h) u hu hr.left
  exact ⟨r u,H.2,H.1⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
