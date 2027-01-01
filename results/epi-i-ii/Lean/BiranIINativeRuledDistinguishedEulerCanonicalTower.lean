import BiranIINativeRuledEulerCanonicalStep
import BiranIINativeRuledMarkedTowerStep
import BiranIINativeHirzebruchDistinguishedCanonicalClass

/-! Simultaneous native Euler and canonical geometry on an arbitrary
finite succession of ordinary marked blowups of the original F_h,
using the actual distinguished negative section, not a supplied
replacement section or a supplied self-intersection number. Each
step keeps the exact indexed native total-transform roster and the
actual ruling to the original projective line. -/
namespace BiranII.NativeRuledDistinguishedEulerCanonicalTower
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchNegativeSection
open BiranII.NativeHirzebruchDistinguishedCanonicalClass
open BiranII.NativeHirzebruchSectionEuler BiranII.NativeHirzebruchFibreEuler
open BiranII.NativeHirzebruchIntegralRuling BiranII.NativeHirzebruchProjectivity
open BiranII.NativeHirzebruchCartierSection BiranII.NativeHirzebruchEulerPolynomial
open BiranII.NativeHirzebruchSectionHigher
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledEulerCanonicalStep
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

def NativeRuledDistinguishedEulerCanonicalConclusion
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    (T : NativeRuledTower k h X π f r) : Prop :=
  let s := nativeHirzebruchNegativeSection k h
  let hs := (actual_native_hirzebruch_negative_quotient_section k h).1
  ∃ (S F : LineBundleClass X) (E : Fin r → LineBundleClass X),
    NativeRuledTotalTransformRoster k h s hs T S F E ∧
    NativeRuledEulerCanonicalInput k h π S F E ∧
    f ≫ (projectiveLine k ↘ Spec (.of k)) = π ∧ IsDominant f ∧ Surjective f

theorem actual_native_distinguished_ruled_euler_canonical_base
    (k : Type u) [Field k] (h : ℕ) :
    NativeRuledDistinguishedEulerCanonicalConclusion
      (NativeRuledTower.base (k := k) (h := h)) := by
  classical
  let X := nativeHirzebruchSurface k h
  let π := nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))
  let s := nativeHirzebruchNegativeSection k h
  let hs := (actual_native_hirzebruch_negative_quotient_section k h).1
  let S₀ := nativeHirzebruchSectionClass k h s hs
  let F₀ := nativeHirzebruchFibreClass k h
  let E₀ : Fin 0 → LineBundleClass X := fun i => Fin.elim0 i
  have hRoot := actual_native_hirzebruch_distinguished_canonical_class k h
  have hSS : (let _ : X.Over (Spec (.of k)) := ⟨π⟩;
      classIntersectionNumber k X S₀ S₀ = -(h : ℤ)) := hRoot.1
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  have hG := actual_native_hirzebruch_smooth_proper_ruling k h
  have hI := actual_native_hirzebruch_integral_ruling k h
  have hEuler : NativeRuledTotalEulerInput k h π S₀ F₀ E₀ := by
    unfold NativeRuledTotalEulerInput
    refine ⟨hI.1,hG.2.2.2,hG.2.2.1,actual_native_hirzebruch_projective k h,?_⟩
    intro x y w
    have hEmpty : nativeRuledTotalMarkedClass S₀ F₀ E₀ x y w = S₀^x * F₀^y := by
      simp [nativeRuledTotalMarkedClass]
    refine ⟨?_,?_⟩
    · rw [hEmpty]
      simpa using actual_native_hirzebruch_euler_polynomial k h s hs x y hSS
    · intro hx L hL d
      rw [hEmpty] at hL
      have hL' : mk L =
          ((mk (actual_native_hirzebruch_section_cartier k h s hs).2.1.toInvertibleSheaf)⁻¹) ^
            (x.toNat:ℤ) * nativeHirzebruchFibreClass k h ^ y := by
        rw [Int.toNat_of_nonneg hx]
        exact hL
      exact actual_native_hirzebruch_section_fibre_higher k h s hs x.toNat y L hL'
        (d+2) (by omega)
  let sm : SmoothOfRelativeDimension 2 π := hG.2.2.1
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  have hK : mk (X.canonicalBundle k 2) =
      S₀^(-2 : ℤ)*F₀^(-((h : ℤ)+2))*∏ i,E₀ i := by
    simpa only [Fin.prod_univ_zero,mul_one] using hRoot.2
  unfold NativeRuledDistinguishedEulerCanonicalConclusion
  refine ⟨S₀,F₀,E₀,NativeRuledTotalTransformRoster.base (k := k) (h := h) (s := s) (hs := hs),
    ?_,rfl,hI.2.2.1,hI.2.2.2⟩
  change NativeRuledEulerCanonicalInput k h π S₀ F₀ E₀
  exact ⟨hEuler,sm,hK⟩

theorem actual_native_distinguished_ruled_euler_canonical_step
    {k : Type u} [Field k] {h : ℕ}
    {Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)} {f : Y ⟶ projectiveLine k} {r t : ℕ}
    (T : NativeRuledTower k h Y π f r)
    (m : Fin t → (Spec (.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hPrior : NativeRuledDistinguishedEulerCanonicalConclusion T) :
    NativeRuledDistinguishedEulerCanonicalConclusion (NativeRuledTower.step T m hm distinct) := by
  classical
  unfold NativeRuledDistinguishedEulerCanonicalConclusion at hPrior
  obtain ⟨S₀,F₀,E₀,hRoster,hOld,hGround,hDom,hSurj⟩ := hPrior
  let s := nativeHirzebruchNegativeSection k h
  let hs := (actual_native_hirzebruch_negative_quotient_section k h).1
  let I : Y.IdealSheafData := ⨅ i, (m i).ker
  let X := I.blowup
  let β : X ⟶ Y := I.blowupToBase
  let T' : NativeRuledTower k h X (β ≫ π) (β ≫ f) (r+t) :=
    NativeRuledTower.step T m hm distinct
  obtain ⟨hCart,hNew⟩ :=
    actual_native_ruled_marked_stage_extend_euler_canonical h π S₀ F₀ E₀ hOld m hm distinct
  let S : LineBundleClass X := LineBundleClass.pullback β S₀
  let F : LineBundleClass X := LineBundleClass.pullback β F₀
  let E : Fin (r+t) → LineBundleClass X :=
    Fin.addCases (fun i => LineBundleClass.pullback β (E₀ i))
      (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹)
  have hRos : NativeRuledTotalTransformRoster k h s hs T' S F E :=
    NativeRuledTotalTransformRoster.step (k := k) (h := h) (s := s) (hs := hs)
      (Y := Y) (π := π) (f := f) (r := r) (t := t) (T := T)
      (m := m) (hm := hm) (distinct := distinct) (S := S₀) (F := F₀) (E := E₀)
      hRoster hCart
  have hNew' : NativeRuledEulerCanonicalInput k h (β ≫ π) S F E := hNew
  have hRuling : (β ≫ f) ≫ (projectiveLine k ↘ Spec (.of k)) = β ≫ π ∧
      IsDominant (β ≫ f) ∧ Surjective (β ≫ f) :=
    actual_native_ruled_ruling_step (k := k) (h := h) π f S₀ F₀ E₀
      hOld.1 hGround hDom hSurj m hm distinct
  change NativeRuledDistinguishedEulerCanonicalConclusion T'
  unfold NativeRuledDistinguishedEulerCanonicalConclusion
  exact ⟨S,F,E,hRos,hNew',hRuling⟩

theorem actual_native_distinguished_ruled_finite_marked_tower_euler_canonical
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    (T : NativeRuledTower k h X π f r) :
    NativeRuledDistinguishedEulerCanonicalConclusion T := by
  induction T with
  | base => exact actual_native_distinguished_ruled_euler_canonical_base k h
  | @step Y π f r t T m hm distinct ih =>
    exact actual_native_distinguished_ruled_euler_canonical_step
      (Y := Y) (π := π) (f := f) (r := r) (t := t) T m hm distinct ih

end
end BiranII.NativeRuledDistinguishedEulerCanonicalTower
