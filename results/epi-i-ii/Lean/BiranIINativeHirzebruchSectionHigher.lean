import BiranIINativeHirzebruchFibreEuler
import BiranIINativeHirzebruchProjectivity
import BiranIINativeHirzebruchCartierSection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum

/-! Higher cohomology for every actual invertible representative of
xS+yF, x≥0, y an arbitrary integer, on the actual F_h. Induct along
the genuine Cartier ideal of the given section. The quotient term
is the true restricted locally free sheaf on the same original P¹.
This proves the original H² vanishing without surface Serre duality
or any assumption on the sign of y or the actual S². -/
namespace BiranII.NativeHirzebruchSectionHigher
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchProjectivity
open BiranII.NativeHirzebruchCartierSection BiranII.NativeHirzebruchFibreEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_section_fibre_higher
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    (x : ℕ) (y : ℤ) (L : InvertibleSheaf (nativeHirzebruchSurface k h))
    (hClass : LineBundleClass.mk L =
      ((LineBundleClass.mk (actual_native_hirzebruch_section_cartier k h s hs).2.1.toInvertibleSheaf)⁻¹)
        ^ (x : ℤ) * nativeHirzebruchFibreClass k h ^ y) :
    ∀ n : ℕ, 2 ≤ n → Subsingleton (Cohomology L.obj n) := by
  let P := projectiveLine k
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  let _ : X.Over (Spec (.of k)) := ⟨π ≫ p⟩
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  have hCart := actual_native_hirzebruch_section_cartier k h s hs
  let I := s.ker
  let hI : I.IsEffectiveCartier := hCart.2.1
  let t : I.subscheme ⟶ P := I.subschemeι ≫ π
  let _ : IsIso t := hCart.2.2
  let _ : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hDimP : topologicalKrullDim P = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one k
  have hDimI : topologicalKrullDim I.subscheme = 1 :=
    t.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans hDimP
  let S : LineBundleClass X := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let F : LineBundleClass X := nativeHirzebruchFibreClass k h
  have hInv : LineBundleClass.mk hI.toInvertibleSheaf = S⁻¹ := by
    change LineBundleClass.mk hI.toInvertibleSheaf = ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)⁻¹
    rw [inv_inv]
  change LineBundleClass.mk L = S ^ (x : ℤ) * F ^ y at hClass
  intro n hn
  have hDim : topologicalKrullDim I.subscheme < (n : ℕ) := by
    rw [hDimI]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega : 1 < n))
  induction x generalizing L with
  | zero =>
      let M := nativeHirzebruchSignedFibreTwist k h y
      have hM := actual_native_hirzebruch_fibre_euler_and_higher k h y
      have hClassM : LineBundleClass.mk M = F ^ y := hM.1
      have hL : LineBundleClass.mk L = LineBundleClass.mk M := by
        rw [Nat.cast_zero,zpow_zero,one_mul] at hClass
        exact hClass.trans hClassM.symm
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
      exact (subsingleton_cohomology_congr e n).mpr (hM.2.2 n hn)
  | succ x ih =>
      let M := L.tensorProduct hI.toInvertibleSheaf
      have hClassM : LineBundleClass.mk M = S ^ (x : ℤ) * F ^ y := by
        change LineBundleClass.mk (L.tensorProduct hI.toInvertibleSheaf) = S ^ (x : ℤ) * F ^ y
        rw [LineBundleClass.mk_tensorProduct,hClass,hInv,Nat.cast_succ,zpow_add,zpow_one]
        calc
          (S ^ (x : ℤ) * S * F ^ y) * S⁻¹ = (S ^ (x : ℤ) * F ^ y) * (S * S⁻¹) := by ac_rfl
          _ = S ^ (x : ℤ) * F ^ y := by rw [mul_inv_cancel,mul_one]
      have hM := ih M hClassM
      let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
      let eTensor : M.obj ≅ E.obj ⊗ I.sheaf :=
        InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
          whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
      have hLeft : Subsingleton (Cohomology (E.obj ⊗ I.sheaf) n) :=
        (subsingleton_cohomology_congr eTensor n).mp hM
      have hRes : Subsingleton
          (Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj n) :=
        Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k
          ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj hDim
      have hRight : Subsingleton (Cohomology (E.obj ⊗ I.pushforwardSubscheme) n) :=
        (I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E n).mpr hRes
      have hExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
      have hMid : Subsingleton (Cohomology (E.obj ⊗ 𝟙_ X.Modules) n) :=
        subsingleton_cohomology_X₂ hExact n hLeft hRight
      exact (subsingleton_cohomology_congr (ρ_ E.obj) n).mp hMid

end
end BiranII.NativeHirzebruchSectionHigher
