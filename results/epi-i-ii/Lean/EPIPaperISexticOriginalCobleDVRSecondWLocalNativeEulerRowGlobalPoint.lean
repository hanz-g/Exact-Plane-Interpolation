import EPIPaperISexticOriginalCobleDVRSecondWLocalNativeEulerRow
import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativePrincipalRange

/-! An actual W point above the given original affine Γ chart and in
one chosen global Euler coordinate open lies in the genuine original
native Rees principal represented by the matching local Euler row.
The proof lifts the point by the true Cartesian square, not by a
replacement model. The supplied global p_z equality is exact. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev n (U : (Y K v).affineOpens) := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev V (U : (Y K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev Z (i : Fin 2) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X i)

theorem original_Coble_W_actual_local_native_Euler_row_contains_global_point
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (P : pullback (j K v U) (q K v) ⟶ standardBinaryProj K)
    (p_z : W K v ⟶ standardBinaryProj K)
    (hP : pullback.snd (j K v U) (q K v)≫p_z=P)
    (i : Fin 2) (a b : D K v U)
    (R : OriginalCobleWLocalNativeEulerRow K v U t s P i a b)
    (x : W K v) (hx : p_z x∈Z K i)
    (hBase : ∃ y : Spec (CommRingCat.of (D K v U)), j K v U y=q K v x) :
    f K v x ∈ V K v U R.index := by
  let J := I K v U
  let H := originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U
  obtain ⟨y,hy⟩ := hBase
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback H y x hy
  have hA : W₀ K v U ≫ P = n K v U ≫ p_z :=
    (congrArg (fun l => W₀ K v U ≫ l) hP.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun l => l≫p_z) H.isoPullback_hom_snd))
  have hZ : (W₀ K v U ≫ P) z=p_z x :=
    (congrArg (fun l => l z) hA).trans
      ((Scheme.Hom.comp_apply (n K v U) p_z z).trans (congrArg p_z hz))
  have hOpen : z∈(W₀ K v U ≫ P) ⁻¹ᵁ Z K i :=
    (Scheme.Hom.mem_preimage _).mpr ((congrArg (fun z => z∈Z K i) hZ).mpr hx)
  let _ : IsOpenImmersion (nativeExceptionalFibreChart J R.index) :=
    nativeExceptionalFibreChart_openImmersion J R.index
  have hRow : z∈(nativeExceptionalFibreChart J R.index).opensRange :=
    (congrArg (fun H' => z∈H') R.range_eq).mpr hOpen
  obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp hRow
  let k := originalCobleDVRSecondGlobalWNativeChart K v U R.index
  let _ : IsOpenImmersion k := original_Coble_DVR_second_global_W_native_principal_isOpenImmersion K v U R.index
  have hk : k w=x := (Scheme.Hom.comp_apply (nativeExceptionalFibreChart J R.index) (n K v U) w).trans
    ((congrArg (n K v U) hw).trans hz)
  have hK : x∈k.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨w,hk⟩
  have hR := original_Coble_DVR_second_global_W_native_principal_range K v U R.index
  exact (congrArg (fun O => x∈O) hR).mp hK

end EPIPaperISexticProj.E0AlgebraicSpecialization
