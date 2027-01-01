import EPIPaperISexticOriginalCobleDVRSecondWLocalReciprocalEulerProjection

/-! The reciprocal Euler coefficient of the already chosen local morphism,
read on the true native second chart of the original ordered pair.
The row R.right_eq and its original ring coordinate determinations
are reused. This is not a global Euler projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev N (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalChartRing (I K v U) s
private abbrev A (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalFibreChart (I K v U) s ≫ W₀ K v U
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
private abbrev V (R : Type u) [CommRing R] (i : Fin 2) := Proj.basicOpen (G R) (MvPolynomial.X i)

private theorem ordered_binary_chart_iso_coefficient
    {B C P : Type u} [CommRing B] [CommRing C] [CommRing P]
    (e : B ≃+* P) (u : C ≃+* P) (x : C) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom
      (((exceptionalBinaryChartIso e u).hom).appTop ((Scheme.ΓSpecIso (CommRingCat.of C)).inv x)) =
      e.symm (u x) := by
  let f : CommRingCat.of C ⟶ CommRingCat.of P := CommRingCat.ofHom u.toRingHom
  let g : CommRingCat.of P ⟶ CommRingCat.of B := CommRingCat.ofHom e.symm.toRingHom
  have ha : (exceptionalBinaryChartIso e u).hom = Spec.map (f ≫ g) := by
    change Spec.map g ≫ Spec.map f = Spec.map (f ≫ g)
    exact (Spec.map_comp f g).symm
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (f ≫ g)).symm x
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
    ((exceptionalBinaryChartIso e u).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of C)).inv x)) = _
  exact (congrArg (fun j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of C) =>
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom (j.appTop ((Scheme.ΓSpecIso (CommRingCat.of C)).inv x))) ha).trans
      ((congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom hn).trans
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv_hom_id_apply (e.symm (u x))))

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_reciprocal_Euler_coefficient_on_true_second_affine_chart
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U)
    (h : ⊤ ≤ (A K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ) ⁻¹ᵁ V K 1) :
    (Scheme.ΓSpecIso (CommRingCat.of (N K v U s))).hom
      ((A K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ).appLE (V K 1) ⊤ h
        (Proj.awayToSection (G K) (MvPolynomial.X (1 : Fin 2)) (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0))) =
      nativeExceptionalChartBase (I K v U) s δ -
        nativeExceptionalChartQuotient (I K v U) s (reesChartRatio (I K v U) s t) := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let F := (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)
  let j := A K v U s
  let e := (exceptionalBinaryChartIso R.e₁ R.u₁).hom
  let k := standardBinaryChartArrow (D K v U) 1
  let H := V (D K v U) 1
  let c := algebraMap (D K v U) (standardBinaryChartRing (D K v U) 1) δ -
    TauCeti.MvPolynomial.awayXRatio (R := D K v U) 1 0
  let c0 := Proj.awayToSection (G K) (MvPolynomial.X (1 : Fin 2)) (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0)
  have hE : j ≫ R.E.hom = e ≫ k :=
    (Category.assoc _ _ _).trans R.right_eq
  have hEq : j ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ = (e ≫ k) ≫ F := by
    change j ≫ R.E.hom ≫ F = _
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ F) hE)
  have hH : H ≤ F ⁻¹ᵁ V K 1 := by
    change H ≤ ((standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)) ⁻¹ᵁ V K 1
    rw [Scheme.Hom.comp_preimage, standardBinaryScalarProjection_preimage_coordinate]
    exact (standardBinaryEulerInfinityChangeIso_preimage (D K v U) δ).2.ge
  have hK : (⊤ : (Spec (CommRingCat.of (N K v U s))).Opens) ≤ (e ≫ k) ⁻¹ᵁ H := by
    rw [Scheme.Hom.comp_preimage]
    have hk : (⊤ : (Spec (CommRingCat.of (standardBinaryChartRing (D K v U) 1))).Opens) ≤ k ⁻¹ᵁ H :=
      Proj.top_le_awayι_preimage_basicOpen (𝒜 := G (D K v U))
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X (D K v U) 1))
        Nat.zero_lt_one
    exact e.preimage_top.ge.trans (e.preimage_mono hk)
  let hComp := hK.trans ((e ≫ k).preimage_mono hH)
  have hC := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE (e ≫ k) F (V K 1) H ⊤ hH hK) c0
  have hCoeff : F.appLE (V K 1) H hH c0 =
      Proj.awayToSection (G (D K v U)) (MvPolynomial.X (1 : Fin 2)) c :=
    actual_standardBinary_reciprocal_Euler_scalar_chart10 K (D K v U) δ hH
  have hChart : (e ≫ k).appLE H ⊤ hK
      (Proj.awayToSection (G (D K v U)) (MvPolynomial.X (1 : Fin 2)) c) =
      ((Scheme.ΓSpecIso (CommRingCat.of (standardBinaryChartRing (D K v U) 1))).inv ≫ e.appTop) c :=
    Proj.comp_awayι_appLE_awayToSection (𝒜 := G (D K v U))
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X (D K v U) 1))
      Nat.zero_lt_one e hK c
  have hSections :
      (j ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ).appLE (V K 1) ⊤ h c0 =
      ((Scheme.ΓSpecIso (CommRingCat.of (standardBinaryChartRing (D K v U) 1))).inv ≫ e.appTop) c :=
    (ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ hEq (V K 1) ⊤ h hComp) c0).trans
      (hC.symm.trans ((congrArg ((e ≫ k).appLE H ⊤ hK).hom hCoeff).trans hChart))
  let τ := nativeExceptionalChartQuotient (I K v U) s (reesChartRatio (I K v U) s t)
  let z := nativeExceptionalChartBase (I K v U) s δ
  have hr : R.u₁ c = R.e₁ (z-τ) := by
    let y := TauCeti.MvPolynomial.awayXRatio (R := D K v U) (1 : Fin 2) (1 : Fin 2).rev
    have hY : y = TauCeti.MvPolynomial.awayXRatio (R := D K v U) 1 0 := by rfl
    have h₀ : R.u₁ (TauCeti.MvPolynomial.awayXRatio (R := D K v U) 1 0) = Polynomial.X :=
      (congrArg R.u₁ hY).symm.trans R.u₁X
    exact (map_sub R.u₁ _ _).trans
      ((congrArg₂ (·-·) (R.u₁C δ) h₀).trans
        ((congrArg₂ (·-·) (R.e₁C δ) R.e₁X).symm.trans (map_sub R.e₁ z τ).symm))
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of (N K v U s))).hom hSections).trans
    ((ordered_binary_chart_iso_coefficient R.e₁ R.u₁ c).trans
      ((congrArg R.e₁.symm hr).trans (R.e₁.symm_apply_apply (z-τ))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
