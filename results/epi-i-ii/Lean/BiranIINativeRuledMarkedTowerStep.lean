import BiranIINativeRuledMarkedTowerBase

/-! The actual original marked stage and ruling transport, type-rigid
on the same literal official blowup. The geometry and the indexed
roster step are checked before the final recursive theorem. -/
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


theorem actual_native_ruled_ruling_step
    {k : Type u} [Field k] {h : ℕ} {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) (f : Y ⟶ projectiveLine k)
    {r : ℕ} (S F : LineBundleClass Y) (E : Fin r → LineBundleClass Y)
    (hPrior : NativeRuledTotalEulerInput k h π S F E)
    (hGround : f ≫ (projectiveLine k ↘ Spec (.of k)) = π)
    (hDom : IsDominant f) (hSurj : Surjective f)
    {t : ℕ} (m : Fin t → (Spec (.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    (β ≫ f) ≫ (projectiveLine k ↘ Spec (.of k)) = β ≫ π ∧
      IsDominant (β ≫ f) ∧ Surjective (β ≫ f) := by
  classical
  intro I β
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,hProper,hSmooth,_hProj,_hEuler⟩ := hPrior
  let _ : IsIntegral Y := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : IsSeparated π := inferInstance
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π m hm distinct
  have hSupp : I.support ≠ ⊤ := by
    intro hTop
    obtain ⟨z,hz⟩ := hOff
    change z ∉ I.support at hz
    exact hz ((congrArg (fun U : TopologicalSpace.Closeds Y => z ∈ U) hTop).mpr
      (show z ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ z))
  let _ : IsModification β := I.isModification_blowupToBase_of_irreducibleSpace hSupp
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsDominant β := inferInstance
  let _ : Surjective β := inferInstance
  let _ : IsDominant f := hDom
  let _ : Surjective f := hSurj
  refine ⟨?_,?_,?_⟩
  · rw [Category.assoc,hGround]
  · exact inferInstanceAs (IsDominant (β ≫ f))
  · exact inferInstanceAs (Surjective (β ≫ f))

theorem actual_native_ruled_marked_tower_step
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)} {f : Y ⟶ projectiveLine k} {r t : ℕ}
    (T : NativeRuledTower k h Y π f r)
    (m : Fin t → (Spec (.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hPrior : NativeRuledMarkedTowerConclusion s hs T) :
    NativeRuledMarkedTowerConclusion s hs (NativeRuledTower.step T m hm distinct) := by
  classical
  unfold NativeRuledMarkedTowerConclusion at hPrior
  obtain ⟨S₀,F₀,E₀,hRoster,hEuler,hGround,hDom,hSurj⟩ := hPrior
  let I : Y.IdealSheafData := ⨅ i, (m i).ker
  let X := I.blowup
  let β : X ⟶ Y := I.blowupToBase
  let T' : NativeRuledTower k h X (β ≫ π) (β ≫ f) (r+t) :=
    NativeRuledTower.step T m hm distinct
  obtain ⟨hCart,hNew⟩ :=
    actual_native_ruled_marked_stage_extend_euler h π S₀ F₀ E₀ hEuler m hm distinct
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
  have hNew' : NativeRuledTotalEulerInput k h (β ≫ π) S F E := hNew
  have hRuling : (β ≫ f) ≫ (projectiveLine k ↘ Spec (.of k)) = β ≫ π ∧
      IsDominant (β ≫ f) ∧ Surjective (β ≫ f) :=
    actual_native_ruled_ruling_step (k := k) (h := h) π f S₀ F₀ E₀
      hEuler hGround hDom hSurj m hm distinct
  change NativeRuledMarkedTowerConclusion s hs T'
  unfold NativeRuledMarkedTowerConclusion
  exact ⟨S,F,E,hRos,hNew',hRuling⟩

end
end BiranII.NativeRuledMarkedTower
