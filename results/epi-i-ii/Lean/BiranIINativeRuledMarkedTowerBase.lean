import BiranIINativeRuledTotalTransformEuler
import BiranIINativeHirzebruchSectionHigher

/-! The actual finite blowup tower rooted at the original F_h,
allowing all further rational marks on the actual preceding surface,
including infinitely near points. The actual ruling is the literal
composition, and its section and fibre classes and every earlier
exceptional class are carried by literal total transforms. The
original S²=-h premise supplies the root Euler polynomial only. -/
namespace BiranII.NativeRuledMarkedTower
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchProjectivity BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchFibreEuler BiranII.NativeHirzebruchSectionEuler
open BiranII.NativeHirzebruchEulerPolynomial BiranII.NativeHirzebruchSectionHigher
open BiranII.NativeRuledTotalTransformEuler BiranII.JointOrdinary
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

inductive NativeRuledTower (k : Type u) [Field k] (h : ℕ) :
    (X : Scheme.{u}) → (X ⟶ Spec (.of k)) → (X ⟶ projectiveLine k) → ℕ → Type (u+1) where
  | base : NativeRuledTower k h (nativeHirzebruchSurface k h)
      (nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))) (nativeHirzebruchRuling k h) 0
  | step {Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)} {f : Y ⟶ projectiveLine k} {r t : ℕ}
      (T : NativeRuledTower k h Y π f r)
      (m : Fin t → (Spec (.of k) ⟶ Y))
      (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
      (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
      NativeRuledTower k h (⨅ i, (m i).ker : Y.IdealSheafData).blowup
        ((⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ π)
        ((⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ f) (r+t)

inductive NativeRuledTotalTransformRoster (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    {X : Scheme.{u}} → {π : X ⟶ Spec (.of k)} → {f : X ⟶ projectiveLine k} → {r : ℕ} →
    NativeRuledTower k h X π f r → LineBundleClass X → LineBundleClass X →
      (Fin r → LineBundleClass X) → Prop where
  | base : NativeRuledTotalTransformRoster k h s hs (NativeRuledTower.base (k := k) (h := h))
      (nativeHirzebruchSectionClass k h s hs) (nativeHirzebruchFibreClass k h)
      (fun i : Fin 0 => Fin.elim0 i)
  | step {Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)} {f : Y ⟶ projectiveLine k} {r t : ℕ}
      {T : NativeRuledTower k h Y π f r}
      {m : Fin t → (Spec (.of k) ⟶ Y)}
      {hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k))}
      {distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))}
      {S F : LineBundleClass Y} {E : Fin r → LineBundleClass Y}
      (hPrior : NativeRuledTotalTransformRoster k h s hs T S F E)
      (hCart : ∀ i, ((m i).ker.comap
        (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase).IsEffectiveCartier) :
      NativeRuledTotalTransformRoster k h s hs (NativeRuledTower.step T m hm distinct)
        (LineBundleClass.pullback (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase S)
        (LineBundleClass.pullback (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase F)
        (Fin.addCases
          (fun i => LineBundleClass.pullback (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase (E i))
          (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹))


def NativeRuledMarkedTowerConclusion {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    (T : NativeRuledTower k h X π f r) : Prop :=
  ∃ (S F : LineBundleClass X) (E : Fin r → LineBundleClass X),
    NativeRuledTotalTransformRoster k h s hs T S F E ∧
    NativeRuledTotalEulerInput k h π S F E ∧
    f ≫ (projectiveLine k ↘ Spec (.of k)) = π ∧ IsDominant f ∧ Surjective f

theorem actual_native_ruled_marked_tower_base
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    (hSS : let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
        ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
      Chow.classIntersectionNumber k (nativeHirzebruchSurface k h)
        (nativeHirzebruchSectionClass k h s hs) (nativeHirzebruchSectionClass k h s hs) = -(h:ℤ))
    : NativeRuledMarkedTowerConclusion s hs (NativeRuledTower.base (k := k) (h := h)) := by
  classical
  unfold NativeRuledMarkedTowerConclusion
  let Y := nativeHirzebruchSurface k h
  let π₀ := nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))
  let _ : Y.Over (Spec (.of k)) := ⟨π₀⟩
  let S := nativeHirzebruchSectionClass k h s hs
  let F := nativeHirzebruchFibreClass k h
  let E : Fin 0 → LineBundleClass Y := fun i => Fin.elim0 i
  have hG := actual_native_hirzebruch_smooth_proper_ruling k h
  have hI := actual_native_hirzebruch_integral_ruling k h
  refine ⟨S,F,E,NativeRuledTotalTransformRoster.base (k := k) (h := h) (s := s) (hs := hs),
    ?_,rfl,hI.2.2.1,hI.2.2.2⟩
  change NativeRuledTotalEulerInput k h π₀ S F E
  unfold NativeRuledTotalEulerInput
  refine ⟨hI.1,hG.2.2.2,hG.2.2.1,actual_native_hirzebruch_projective k h,?_⟩
  intro x y w
  have hEmpty : nativeRuledTotalMarkedClass S F E x y w = S^x * F^y := by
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

end
end BiranII.NativeRuledMarkedTower
