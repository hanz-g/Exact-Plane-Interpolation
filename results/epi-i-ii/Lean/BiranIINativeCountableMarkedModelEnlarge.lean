import BiranIINativeCountableAlgClosedSubfield
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Enlargement of a chosen countable coefficient subfield after one has
read further actual finite direction coefficients, but before choosing
independent drift. The existing model and every existing labelled mark
are carried by actual Cartesian base change. The old included field
and the morphisms are retained, not replaced by arbitrary isomorphic
fields or independently selected marks. -/
namespace BiranII.NativeCountableMarkedModelEnlarge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_enlarge_countable_marked_field_model
    (K : Type u) [Field K] [IsAlgClosed K]
    (k₀ : Subfield K) [Countable k₀]
    {Y₀ Y : Scheme.{u}} (π₀ : Y₀ ⟶ Spec (.of k₀))
    (π : Y ⟶ Spec (.of K)) (a : Y ⟶ Y₀)
    (H : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom k₀.subtype)))
    (ι : Type w)
    (p₀ : ι → (Spec (.of k₀) ⟶ Y₀)) (p : ι → (Spec (.of K) ⟶ Y))
    (hp₀ : ∀ i, p₀ i ≫ π₀ = 𝟙 _) (hp : ∀ i, p i ≫ π = 𝟙 _)
    (hMark : ∀ i, Spec.map (CommRingCat.ofHom k₀.subtype) ≫ p₀ i = p i ≫ a)
    (s : Set K) (hs : s.Countable) :
    ∃ (k₁ : Subfield K) (hle : k₀ ≤ k₁),
      let μ := Spec.map (CommRingCat.ofHom (Subfield.inclusion hle))
      let ν₁ := Spec.map (CommRingCat.ofHom k₁.subtype)
      let Y₁ := pullback π₀ μ
      let ρ : Y₁ ⟶ Y₀ := pullback.fst π₀ μ
      let π₁ : Y₁ ⟶ Spec (.of k₁) := pullback.snd π₀ μ
      ∃ (a₁ : Y ⟶ Y₁) (p₁ : ι → (Spec (.of k₁) ⟶ Y₁)),
        Countable k₁ ∧ IsAlgClosed k₁ ∧ s ⊆ (k₁ : Set K) ∧
        k₁.subtype.comp (Subfield.inclusion hle) = k₀.subtype ∧
        ν₁ ≫ μ = Spec.map (CommRingCat.ofHom k₀.subtype) ∧
        IsPullback a₁ π π₁ ν₁ ∧ a₁ ≫ ρ = a ∧
        (∀ i, p₁ i ≫ π₁ = 𝟙 _) ∧
        (∀ i, p₁ i ≫ ρ = μ ≫ p₀ i) ∧
        (∀ i, ν₁ ≫ p₁ i = p i ≫ a₁) := by
  classical
  obtain ⟨k₁,hCount,hClosed,hS,_,hMem,_⟩ :=
    BiranII.NativeCountableAlgClosedSubfield.actual_native_countable_algClosed_subfield
      k₀ K k₀.subtype s hs
  have hle : k₀ ≤ k₁ := fun x hx => hMem ⟨x,hx⟩
  have hInc : k₁.subtype.comp (Subfield.inclusion hle) = k₀.subtype :=
    RingHom.ext fun _ => rfl
  let m : CommRingCat.of k₀ ⟶ CommRingCat.of k₁ := CommRingCat.ofHom (Subfield.inclusion hle)
  let j : CommRingCat.of k₁ ⟶ CommRingCat.of K := CommRingCat.ofHom k₁.subtype
  let μ := Spec.map m
  let ν₁ := Spec.map j
  have hComp : m ≫ j = CommRingCat.ofHom k₀.subtype :=
    CommRingCat.hom_ext hInc
  have hTower : ν₁ ≫ μ = Spec.map (CommRingCat.ofHom k₀.subtype) := by
    change Spec.map j ≫ Spec.map m = _
    rw [← Spec.map_comp,hComp]
  let Y₁ := pullback π₀ μ
  let ρ : Y₁ ⟶ Y₀ := pullback.fst π₀ μ
  let π₁ : Y₁ ⟶ Spec (.of k₁) := pullback.snd π₀ μ
  have H₀ : IsPullback ρ π₁ π₀ μ := IsPullback.of_hasPullback π₀ μ
  have Hout : IsPullback a π π₀ (ν₁ ≫ μ) := by rw [hTower]; exact H
  have hA : a ≫ π₀ = (π ≫ ν₁) ≫ μ := by
    rw [Category.assoc]
    exact Hout.w
  let a₁ : Y ⟶ Y₁ := H₀.lift a (π ≫ ν₁) hA
  have hF : a₁ ≫ ρ = a := H₀.lift_fst _ _ _
  have hP : a₁ ≫ π₁ = π ≫ ν₁ := H₀.lift_snd _ _ _
  have H₁ : IsPullback a₁ π π₁ ν₁ := Hout.of_right' H₀
  have hQ (i : ι) : (μ ≫ p₀ i) ≫ π₀ = (𝟙 (Spec (.of k₁))) ≫ μ := by
    rw [Category.assoc,hp₀ i,Category.comp_id,Category.id_comp]
  let p₁ (i : ι) : Spec (.of k₁) ⟶ Y₁ := H₀.lift (μ ≫ p₀ i) (𝟙 _) (hQ i)
  have hpF (i : ι) : p₁ i ≫ ρ = μ ≫ p₀ i := H₀.lift_fst _ _ _
  have hpP (i : ι) : p₁ i ≫ π₁ = 𝟙 _ := H₀.lift_snd _ _ _
  have hpRead (i : ι) : ν₁ ≫ p₁ i = p i ≫ a₁ := by
    apply H₀.hom_ext
    · calc
        _ = ν₁ ≫ (μ ≫ p₀ i) := by rw [Category.assoc,hpF i]
        _ = (ν₁ ≫ μ) ≫ p₀ i := (Category.assoc _ _ _).symm
        _ = Spec.map (CommRingCat.ofHom k₀.subtype) ≫ p₀ i := by rw [hTower]
        _ = p i ≫ a := hMark i
        _ = _ := by rw [Category.assoc,hF]
    · calc
        _ = ν₁ := by rw [Category.assoc,hpP i,Category.comp_id]
        _ = _ := by rw [Category.assoc,hP,← Category.assoc,hp i,Category.id_comp]
  exact ⟨k₁,hle,a₁,p₁,hCount,hClosed,hS,hInc,hTower,H₁,hF,hpP,hpF,hpRead⟩

end
end BiranII.NativeCountableMarkedModelEnlarge
