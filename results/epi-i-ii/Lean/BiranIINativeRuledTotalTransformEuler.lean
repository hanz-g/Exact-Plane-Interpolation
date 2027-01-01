import BiranIINativeHirzebruchMarkedEuler
import BiranIIActualOriginalOrdinarySurfaceAllSignedHTwo

/-! The exact total-transform Euler and higher-cohomology induction
step on a ruled-root blowup tower. It propagates both old section
and fibre classes, and all previous exceptional classes, by their
literal pullbacks. New classes are inverses of the actual Cartier
ideals on the same marked blowup. The arbitrary-surface geometric
stage and cohomology comparison are existing strict proofs. -/
namespace BiranII.NativeRuledTotalTransformEuler
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.JointOrdinary BiranII.NativeOfficialOrdinaryMarkedSignedEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

def nativeRuledTotalMarkedClass {X : Scheme.{u}} {r : ℕ}
    (S F : LineBundleClass X) (E : Fin r → LineBundleClass X) (x y : ℤ)
    (w : Fin r → ℕ) : LineBundleClass X :=
  S^x * F^y * ∏ j, E j ^ (-(w j:ℤ))

def NativeRuledTotalEulerInput (k : Type u) [Field k] (h : ℕ) {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) : Prop :=
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  IsIntegral X ∧ IsProper π ∧ SmoothOfRelativeDimension 2 π ∧ X.IsProjectiveOver k ∧
  ∀ (x y : ℤ) (w : Fin r → ℕ),
    2 * LineBundleClass.eulerCharBelow k (nativeRuledTotalMarkedClass S F E x y w) 3 =
      (x+1)*(2*y+2-(h:ℤ)*x) - ∑ j, (w j:ℤ)*((w j:ℤ)+1) ∧
    (0 ≤ x → ∀ L : InvertibleSheaf X, mk L = nativeRuledTotalMarkedClass S F E x y w →
      ∀ d : ℕ, Subsingleton (Cohomology L.obj (d+2)))

theorem actual_native_ruled_marked_stage_extend_euler
    {k : Type u} [Field k] (h : ℕ) {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) {r : ℕ}
    (S₀ F₀ : LineBundleClass Y) (E₀ : Fin r → LineBundleClass Y)
    (hPrior : NativeRuledTotalEulerInput k h π S₀ F₀ E₀)
    {t : ℕ} (m : Fin t → (Spec (.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let _X := I.blowup
    let β := I.blowupToBase
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      NativeRuledTotalEulerInput k h (β ≫ π)
        (LineBundleClass.pullback β S₀) (LineBundleClass.pullback β F₀)
        (Fin.addCases (fun i => LineBundleClass.pullback β (E₀ i))
          (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹)) := by
  classical
  intro I X β
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,hProper,hSmooth,hProj,hPrior⟩ := hPrior
  let _ : IsIntegral Y := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Y.IsProjectiveOver k := hProj
  let _ : IsSeparated π := inferInstance
  let Q₀ := InvertibleSheaf.trivial Y
  have hQ₀ : mk Q₀ = nativeRuledTotalMarkedClass S₀ F₀ E₀ 0 0 (fun _ => 0) := by
    simp [nativeRuledTotalMarkedClass,Q₀]
  have hZero : Subsingleton (Cohomology Q₀.obj 2) :=
    (hPrior 0 0 (fun _ => 0)).2 le_rfl Q₀ hQ₀ 0
  obtain ⟨hCart,hIntX,hProperX,hSmoothX,hProjX,_hHigh⟩ :=
    actual_original_ordinary_surface_all_signed_hTwo π hProj m hm distinct Q₀ hZero
  have hNe := actual_original_surface_off_finite_marks_nonempty π m hm distinct
  let A (j : Fin t) : LineBundleClass X := mk (hCart j).toInvertibleSheaf
  let S := LineBundleClass.pullback β S₀
  let F := LineBundleClass.pullback β F₀
  let E : Fin (r+t) → LineBundleClass X :=
    Fin.addCases (fun i => LineBundleClass.pullback β (E₀ i)) (fun j => (A j)⁻¹)
  have hLeft (i : Fin r) : E (Fin.castAdd t i) = LineBundleClass.pullback β (E₀ i) :=
    Fin.addCases_left i
  have hRight (j : Fin t) : E (Fin.natAdd r j) = (A j)⁻¹ := Fin.addCases_right j
  have hFactor (x y : ℤ) (w : Fin (r+t) → ℕ) :
      nativeRuledTotalMarkedClass S F E x y w =
        LineBundleClass.pullback β (nativeRuledTotalMarkedClass S₀ F₀ E₀ x y
          (fun i => w (Fin.castAdd t i))) *
        ∏ j : Fin t, A j ^ (w (Fin.natAdd r j):ℤ) := by
    have hpProd : LineBundleClass.pullback β (∏ i : Fin r, E₀ i ^ (-(w (Fin.castAdd t i):ℤ))) =
        ∏ i : Fin r, LineBundleClass.pullback β (E₀ i ^ (-(w (Fin.castAdd t i):ℤ))) :=
      map_prod (LineBundleClass.pullbackHom β)
        (fun i => E₀ i ^ (-(w (Fin.castAdd t i):ℤ))) Finset.univ
    unfold nativeRuledTotalMarkedClass
    rw [Fin.prod_univ_add, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_zpow, LineBundleClass.pullback_zpow,hpProd]
    simp only [S,F,hLeft,hRight,LineBundleClass.pullback_zpow,inv_zpow',neg_neg,mul_assoc]
  refine ⟨hCart,?_⟩
  change NativeRuledTotalEulerInput k h (β ≫ π) S F E
  unfold NativeRuledTotalEulerInput
  refine ⟨hIntX,hProperX,hSmoothX,hProjX,?_⟩
  intro x y w
  let w₀ : Fin r → ℕ := fun i => w (Fin.castAdd t i)
  let w₁ : Fin t → ℤ := fun j => (w (Fin.natAdd r j):ℤ)
  let b := nativeRuledTotalMarkedClass S₀ F₀ E₀ x y w₀
  obtain ⟨Q,hQ⟩ := LineBundleClass.mk_surjective b
  have hB := hPrior x y w₀
  have hn (j : Fin t) : -1 ≤ w₁ j :=
    le_trans (by decide : (-1:ℤ) ≤ 0) (Int.natCast_nonneg (w (Fin.natAdd r j)))
  obtain ⟨hCart',M,hClass,_hFr,_hFinite,hHigher,_hEuler,hDouble⟩ :=
    actual_native_official_ordinary_marked_signed_euler π m hm distinct hNe
      Q.obj (EPI.ExtRow.Thickening.frames_line Q) w₁ hn
  have hCartEq : hCart' = hCart := Subsingleton.elim _ _
  subst hCart'
  have hClassM : mk M = LineBundleClass.pullback β (mk Q) * ∏ j, A j ^ w₁ j := hClass
  have hM : mk M = nativeRuledTotalMarkedClass S F E x y w := by
    rw [hQ] at hClassM
    exact hClassM.trans (hFactor x y w).symm
  have hCost : (∑ j, (w j:ℤ)*((w j:ℤ)+1)) =
      (∑ i : Fin r, (w₀ i:ℤ)*((w₀ i:ℤ)+1)) + (∑ j : Fin t,w₁ j*(w₁ j+1)) := by
    exact Fin.sum_univ_add (fun j : Fin (r+t) => (w j:ℤ)*((w j:ℤ)+1))
  refine ⟨?_,?_⟩
  · have hE := hDouble 1
    change 2 * eulerCharBelow k X M.obj 3 = 2 * eulerCharBelow k Y Q.obj 3 -
      ∑ j,w₁ j*(w₁ j+1) at hE
    rw [← LineBundleClass.eulerCharBelow_mk k M 3,← LineBundleClass.eulerCharBelow_mk k Q 3,
      hM,hQ] at hE
    have hEulerPrior : 2 * LineBundleClass.eulerCharBelow k b 3 =
      (x+1)*(2*y+2-(h:ℤ)*x) - ∑ i,(w₀ i:ℤ)*((w₀ i:ℤ)+1) := hB.1
    rw [hEulerPrior] at hE
    rw [hCost]
    omega
  · intro hx L hL d
    have hQ' : mk Q = nativeRuledTotalMarkedClass S₀ F₀ E₀ x y w₀ := hQ
    have hQHigh : Subsingleton (Cohomology Q.obj (d+2)) := hB.2 hx Q hQ' d
    obtain ⟨e⟩ := hHigher d
    have hMHigh : Subsingleton (Cohomology M.obj (d+2)) :=
      e.toEquiv.subsingleton_congr.mpr hQHigh
    obtain ⟨a⟩ := LineBundleClass.mk_eq_mk_iff.mp (hL.trans hM.symm)
    exact (subsingleton_cohomology_congr a (d+2)).mpr hMHigh

end
end BiranII.NativeRuledTotalTransformEuler
