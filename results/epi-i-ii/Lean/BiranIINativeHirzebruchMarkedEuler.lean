import BiranIINativeHirzebruchEulerPolynomial
import BiranIIActualOriginalOrdinarySurfaceOffFiniteMarks
import BiranIINativeOfficialOrdinaryMarkedSignedEuler
import EPIThickeningCentralDivisor

/-! Exact first marked stage of the original ruled endpoint lemma.
Keep the supplied actual rational marks on F_h and the actual
base line representing xS+yF, with the printed S²=-h. The ordinary
signed comparison supplies the literal exceptional ideal factors
and actual higher-cohomology equivalences, and subtracts the true
doubled jet length. Off-centre nonemptiness is proved, not assumed.
The statement is independent of the later H²-vanishing induction. -/
namespace BiranII.NativeHirzebruchMarkedEuler
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchFibreEuler BiranII.NativeHirzebruchSectionEuler
open BiranII.NativeHirzebruchEulerPolynomial
open BiranII.JointOrdinary BiranII.NativeOfficialOrdinaryMarkedSignedEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_hirzebruch_marked_euler
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    (x y : ℤ) (D₀ : InvertibleSheaf (nativeHirzebruchSurface k h))
    (hD : LineBundleClass.mk D₀ = nativeHirzebruchSectionClass k h s hs ^ x *
      nativeHirzebruchFibreClass k h ^ y)
    {ι : Type w} [Fintype ι]
    (m : ι → (Spec (.of k) ⟶ nativeHirzebruchSurface k h))
    (hm : ∀ i, m i ≫ (nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))) =
      𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (u : ι → ℕ) :
    let Y := nativeHirzebruchSurface k h
    let π := nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    Chow.classIntersectionNumber k Y S S = -(h:ℤ) →
    ∃ (hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier) (M : InvertibleSheaf X),
      LineBundleClass.mk M = LineBundleClass.pullback β (S ^ x * F ^ y) *
        (∏ i, LineBundleClass.mk (hCart i).toInvertibleSheaf ^ (u i:ℤ)) ∧
      (∀ d : ℕ, Nonempty (Cohomology M.obj (d+2) ≃ₗ[k] Cohomology D₀.obj (d+2))) ∧
      2 * LineBundleClass.eulerCharBelow k (LineBundleClass.mk M) 3 =
        (x+1)*(2*y+2-(h:ℤ)*x) - ∑ i, (u i:ℤ)*((u i:ℤ)+1) := by
  let Y := nativeHirzebruchSurface k h
  let π : Y ⟶ Spec (.of k) :=
    nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  let _ : IsIntegral Y := (actual_native_hirzebruch_integral_ruling k h).1
  have hGeom := actual_native_hirzebruch_smooth_proper_ruling k h
  let _ : SmoothOfRelativeDimension 2 π := hGeom.2.2.1
  let _ : IsProper π := hGeom.2.2.2
  let _ : IsSeparated π := inferInstance
  let I : Y.IdealSheafData := ⨅ i, (m i).ker
  let X := I.blowup
  let β := I.blowupToBase
  let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
  let S := nativeHirzebruchSectionClass k h s hs
  let F := nativeHirzebruchFibreClass k h
  change Chow.classIntersectionNumber k Y S S = -(h:ℤ) →
    ∃ (hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier) (M : InvertibleSheaf X),
      LineBundleClass.mk M = LineBundleClass.pullback β (S ^ x * F ^ y) *
        (∏ i, LineBundleClass.mk (hCart i).toInvertibleSheaf ^ (u i:ℤ)) ∧
      (∀ d : ℕ, Nonempty (Cohomology M.obj (d+2) ≃ₗ[k] Cohomology D₀.obj (d+2))) ∧
      2 * LineBundleClass.eulerCharBelow k (LineBundleClass.mk M) 3 =
        (x+1)*(2*y+2-(h:ℤ)*x) - ∑ i, (u i:ℤ)*((u i:ℤ)+1)
  intro hSS
  have hNe := actual_original_surface_off_finite_marks_nonempty π m hm distinct
  let n : ι → ℤ := fun i => (u i : ℤ)
  have hn (i : ι) : -1 ≤ n i :=
    le_trans (by decide : (-1:ℤ) ≤ 0) (Int.natCast_nonneg (u i))
  obtain ⟨hCart,M,hClass,_hFr,_hFinite,hHigh,_hE,hDouble⟩ :=
    actual_native_official_ordinary_marked_signed_euler π m hm distinct hNe
      D₀.obj (EPI.ExtRow.Thickening.frames_line D₀) n hn
  have hClassM : LineBundleClass.mk M = LineBundleClass.pullback β (LineBundleClass.mk D₀) *
      (∏ i, LineBundleClass.mk (hCart i).toInvertibleSheaf ^ (u i:ℤ)) := hClass
  change LineBundleClass.mk D₀ = S ^ x * F ^ y at hD
  rw [hD] at hClassM
  have hBase :
      2 * LineBundleClass.eulerCharBelow k (S ^ x * F ^ y) 3 =
        (x+1)*(2*y+2-(h:ℤ)*x) :=
    actual_native_hirzebruch_euler_polynomial k h s hs x y hSS
  have hE := hDouble 1
  change 2 * eulerCharBelow k X M.obj 3 = 2 * eulerCharBelow k Y D₀.obj 3 -
    ∑ i, (u i:ℤ)*((u i:ℤ)+1) at hE
  rw [← LineBundleClass.eulerCharBelow_mk k M 3,
    ← LineBundleClass.eulerCharBelow_mk k D₀ 3,hD,hBase] at hE
  exact ⟨hCart,M,hClassM,hHigh,hE⟩

end
end BiranII.NativeHirzebruchMarkedEuler
