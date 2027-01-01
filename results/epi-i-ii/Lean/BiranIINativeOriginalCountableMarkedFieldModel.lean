import BiranIINativeSimultaneousFieldPointMarks
import BiranIINativeSmoothIntegralFieldModel
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! From a given actual proper affine coefficient stage and its original
Cartesian field extension, construct the literal pullback model over the
single selected countable subfield, with all old marked sections unchanged
after field extension. This theorem does not assume an arbitrary line class
descends, and does not assert that the coefficient stage exists. -/
namespace BiranII.NativeOriginalCountableMarkedFieldModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_countable_marked_field_model
    (K : Type u) [Field K] [IsAlgClosed K]
    {S Z Y : Scheme.{u}} [IsAffine S]
    [LocallyOfFinitePresentation (terminal.from S)]
    (pA : Z ⟶ S) [IsProper pA] [LocallyOfFinitePresentation pA]
    (b : Spec (.of K) ⟶ S) (π : Y ⟶ Spec (.of K))
    [Smooth π] [IsIntegral Y]
    (a : Y ⟶ Z) (H : IsPullback a π pA b)
    (ι : Type w) [Finite ι] (q : ι → (Spec (.of K) ⟶ Y))
    (hq : ∀ i, q i ≫ π = 𝟙 _) (s : Set K) (hs : s.Countable) :
    ∃ (k₀ : Subfield K) (g : Spec (.of k₀) ⟶ S)
        (a₀ : Y ⟶ pullback pA g)
        (q₀ : ι → (Spec (.of k₀) ⟶ pullback pA g)),
      let Y₀ := pullback pA g
      let ν := Spec.map (CommRingCat.ofHom k₀.subtype)
      let ρ : Y₀ ⟶ Z := pullback.fst pA g
      let π₀ : Y₀ ⟶ Spec (.of k₀) := pullback.snd pA g
      Countable k₀ ∧ IsAlgClosed k₀ ∧ s ⊆ (k₀ : Set K) ∧
      ν ≫ g = b ∧ IsPullback a₀ π π₀ ν ∧ a₀ ≫ ρ = a ∧
      (∀ i, q₀ i ≫ π₀ = 𝟙 _) ∧ (∀ i, ν ≫ q₀ i = q i ≫ a₀) ∧
      (Function.Injective q → Function.Injective q₀) ∧
      IsProper π₀ ∧ Smooth π₀ ∧ IsIntegral Y₀ ∧ GeometricallyIntegral π₀ ∧
      topologicalKrullDim Y = topologicalKrullDim Y₀ := by
  classical
  let _ : Countable Γ(S,⊤) :=
    BiranII.NativeCountableAffineStage.actual_native_finite_stage_global_sections_countable S
  have hr (i : ι) : (q i ≫ a) ≫ pA = b := by
    rw [Category.assoc,H.w,← Category.assoc,hq i,Category.id_comp]
  obtain ⟨_,_,_,k₀,_,g,r₀,hCount,hClosed,hS,_,_,hBase,hRel,hLift⟩ :=
    BiranII.NativeSimultaneousFieldPointMarks.actual_native_simultaneous_field_point_mark_factor
      K pA b ι (fun i => q i ≫ a) hr s hs
  let _ : IsAlgClosed k₀ := hClosed
  let Y₀ := pullback pA g
  let ν : Spec (.of K) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom k₀.subtype)
  let ρ : Y₀ ⟶ Z := pullback.fst pA g
  let π₀ : Y₀ ⟶ Spec (.of k₀) := pullback.snd pA g
  have H₀ : IsPullback ρ π₀ pA g := IsPullback.of_hasPullback pA g
  have Hout : IsPullback a π pA (ν ≫ g) := by
    change IsPullback a π pA (Spec.map (CommRingCat.ofHom k₀.subtype) ≫ g)
    rw [hBase]
    exact H
  have hA : a ≫ pA = (π ≫ ν) ≫ g := by
    rw [Category.assoc]
    exact Hout.w
  let a₀ : Y ⟶ Y₀ := H₀.lift a (π ≫ ν) hA
  have hF : a₀ ≫ ρ = a := H₀.lift_fst _ _ _
  have hP : a₀ ≫ π₀ = π ≫ ν := H₀.lift_snd _ _ _
  have H₁ : IsPullback a₀ π π₀ ν := Hout.of_right' H₀
  have hQ (i : ι) : r₀ i ≫ pA = (𝟙 (Spec (.of k₀))) ≫ g := by
    rw [Category.id_comp]
    exact hRel i
  let q₀ (i : ι) : Spec (.of k₀) ⟶ Y₀ := H₀.lift (r₀ i) (𝟙 _) (hQ i)
  have hqF (i : ι) : q₀ i ≫ ρ = r₀ i := H₀.lift_fst _ _ _
  have hqP (i : ι) : q₀ i ≫ π₀ = 𝟙 _ := H₀.lift_snd _ _ _
  have hMark (i : ι) : ν ≫ q₀ i = q i ≫ a₀ := by
    apply H₀.hom_ext
    · calc
        _ = ν ≫ r₀ i := by rw [Category.assoc,hqF i]
        _ = q i ≫ a := hLift i
        _ = _ := by rw [Category.assoc,hF]
    · calc
        _ = ν := by rw [Category.assoc,hqP i,Category.comp_id]
        _ = _ := by rw [Category.assoc,hP,← Category.assoc,hq i,Category.id_comp]
  have hInject : Function.Injective q → Function.Injective q₀ := by
    intro h i j hij
    apply h
    apply H₁.hom_ext
    · calc
        _ = ν ≫ q₀ i := (hMark i).symm
        _ = ν ≫ q₀ j := congrArg (fun f : Spec (.of k₀) ⟶ Y₀ => ν ≫ f) hij
        _ = _ := hMark j
    · exact (hq i).trans (hq j).symm
  have hProper : IsProper π₀ := MorphismProperty.of_isPullback H₀ ‹IsProper pA›
  have H₁' : IsPullback a₀ π π₀
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))) := H₁
  obtain ⟨hSmooth,hIntegral,_,hDim⟩ :=
    BiranII.NativeSmoothIntegralFieldModel.actual_native_smooth_integral_field_model k₀ K π₀ π a₀ H₁'
  let _ : Smooth π₀ := hSmooth
  let _ : IsIntegral Y₀ := hIntegral
  let _ : JacobsonSpace Y₀ := LocallyOfFiniteType.jacobsonSpace π₀
  obtain ⟨x,hx⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set Y₀)) Set.univ_nonempty isOpen_univ.isLocallyClosed
  have hGeom : GeometricallyIntegral π₀ :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section
      (pointOfClosedPoint_comp π₀ x hx.2)
  exact ⟨k₀,g,a₀,q₀,hCount,hClosed,hS,hBase,H₁,hF,hqP,hMark,hInject,hProper,
    hSmooth,hIntegral,hGeom,hDim⟩

end
end BiranII.NativeOriginalCountableMarkedFieldModel
