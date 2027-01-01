import BiranIINativeRuledDistinguishedEulerCanonicalTower
import BiranIINativeHirzebruchRootPicard
import BiranIIActualOriginalMarkedStagePicardGeneration

/-! Integral Picard generation for the actual total-transform roster of
a finite marked ruled blowup tower. All signed integer coefficients are
allowed; each exceptional class is the literal Cartier inverse on the
same marked blowup. -/
namespace BiranII.NativeRuledTotalPicardGeneration
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchRootPicard
open BiranII.NativeRuledMarkedTower BiranII.NativeRuledTotalTransformEuler
open BiranII.NativeRuledEulerCanonicalStep BiranII.NativeRuledDistinguishedEulerCanonicalTower
open BiranII.JointOrdinary
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_marked_stage_picard_generation
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    {r t : ℕ} (S F : LineBundleClass Y) (E : Fin r → LineBundleClass Y)
    (hGen : ∀ b : LineBundleClass Y, ∃ (x y : ℤ) (w : Fin r → ℤ),
      b = S^x * F^y * ∏ i, E i ^ (-w i))
    (m : Fin t → (Spec (.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hCart : ∀ i, ((m i).ker.comap
      (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase).IsEffectiveCartier) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let E' : Fin (r+t) → LineBundleClass I.blowup :=
      Fin.addCases (fun i => LineBundleClass.pullback β (E i))
        (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹)
    ∀ a : LineBundleClass I.blowup, ∃ (x y : ℤ) (w : Fin (r+t) → ℤ),
      a = (LineBundleClass.pullback β S)^x *
        (LineBundleClass.pullback β F)^y * ∏ i, E' i ^ (-w i) := by
  classical
  intro I β E'
  let X := I.blowup
  let A (j : Fin t) : LineBundleClass X := mk (hCart j).toInvertibleSheaf
  have hLeft (i : Fin r) : E' (Fin.castAdd t i) = LineBundleClass.pullback β (E i) :=
    Fin.addCases_left i
  have hRight (j : Fin t) : E' (Fin.natAdd r j) = (A j)⁻¹ :=
    Fin.addCases_right j
  obtain ⟨hCartG,hGenX⟩ := actual_original_marked_stage_picard_generation π m hm distinct
  have hEq : hCartG = hCart := Subsingleton.elim _ _
  subst hCartG
  have hFactor (x y : ℤ) (w : Fin (r+t) → ℤ) :
      (LineBundleClass.pullback β S)^x * (LineBundleClass.pullback β F)^y *
          (∏ i, E' i ^ (-w i)) =
        LineBundleClass.pullback β
          (S^x * F^y * ∏ i : Fin r, E i ^ (-w (Fin.castAdd t i))) *
          ∏ j : Fin t, A j ^ w (Fin.natAdd r j) := by
    have hpProd : LineBundleClass.pullback β
        (∏ i : Fin r, E i ^ (-w (Fin.castAdd t i))) =
        ∏ i : Fin r, LineBundleClass.pullback β (E i ^ (-w (Fin.castAdd t i))) :=
      map_prod (LineBundleClass.pullbackHom β)
        (fun i => E i ^ (-w (Fin.castAdd t i))) Finset.univ
    rw [Fin.prod_univ_add,LineBundleClass.pullback_mul,LineBundleClass.pullback_mul,
      LineBundleClass.pullback_zpow,LineBundleClass.pullback_zpow,hpProd]
    simp only [hLeft,hRight,LineBundleClass.pullback_zpow,inv_zpow',neg_neg,mul_assoc]
  intro a
  obtain ⟨b,v,hb⟩ := hGenX a
  obtain ⟨x,y,u,hu⟩ := hGen b
  refine ⟨x,y,Fin.addCases u v,?_⟩
  rw [hFactor]
  simp only [Fin.addCases_left,Fin.addCases_right,← hu]
  exact hb

theorem actual_native_ruled_total_picard_generation
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E) :
    ∀ a : LineBundleClass X, ∃ (x y : ℤ) (w : Fin r → ℤ),
      a = S^x * F^y * ∏ i, E i ^ (-w i) := by
  induction hRoster with
  | base =>
    intro a
    obtain ⟨x,y,hxy⟩ := actual_native_hirzebruch_root_picard_generator k h s hs a
    refine ⟨x,y,fun i => Fin.elim0 i,?_⟩
    rw [Fin.prod_univ_zero,mul_one]
    exact hxy
  | @step Y π f r t T m hm distinct S F E _hPrior hCart ih =>
    have hFull := actual_native_distinguished_ruled_finite_marked_tower_euler_canonical T
    unfold NativeRuledDistinguishedEulerCanonicalConclusion at hFull
    obtain ⟨_S,_F,_E,_hRos,hEC,_hG,_hD,_hSu⟩ := hFull
    have hEuler := hEC.1
    unfold NativeRuledTotalEulerInput at hEuler
    obtain ⟨hInt,hProper,hSmooth,_hProj,_hFormula⟩ := hEuler
    let _ : IsIntegral Y := hInt
    let _ : IsProper π := hProper
    let _ : SmoothOfRelativeDimension 2 π := hSmooth
    exact actual_native_ruled_marked_stage_picard_generation π S F E ih m hm distinct hCart

end
end BiranII.NativeRuledTotalPicardGeneration
