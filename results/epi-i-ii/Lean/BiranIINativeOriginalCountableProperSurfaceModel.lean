import BiranIINativeOriginalCountableMarkedFieldModel
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! Every actual proper smooth marked surface over an algebraically
closed field has a countable algebraically closed field model. The
proper finite-presentation stage is chosen by the actual native
proper limit theorem, not supplied as a hypothesis. The original
marked sections and Cartesian map are preserved. -/
namespace BiranII.NativeOriginalCountableProperSurfaceModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeOriginalCountableMarkedFieldModel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_exists_original_countable_proper_surface_model
    (K : Type u) [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (.of K))
    [IsProper π] [Smooth π] [IsIntegral Y] (hDim : topologicalKrullDim Y = 2)
    (ι : Type w) [Finite ι] (p : ι → (Spec (.of K) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 _)
    (hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum K)))
    (s : Set K) (hs : s.Countable) :
    ∃ (k₀ : Subfield K) (Y₀ : Scheme.{u}) (π₀ : Y₀ ⟶ Spec (.of k₀))
        (a : Y ⟶ Y₀) (p₀ : ι → (Spec (.of k₀) ⟶ Y₀)),
      Countable k₀ ∧ IsAlgClosed k₀ ∧ s ⊆ (k₀ : Set K) ∧
      IsPullback a π π₀ (Spec.map (CommRingCat.ofHom k₀.subtype)) ∧
      (∀ i, p₀ i ≫ π₀ = 𝟙 _) ∧
      (∀ i, Spec.map (CommRingCat.ofHom k₀.subtype) ≫ p₀ i = p i ≫ a) ∧
      Function.Injective (fun i => p₀ i (⊥ : PrimeSpectrum k₀)) ∧
      IsProper π₀ ∧ SmoothOfRelativeDimension 2 π₀ ∧ IsIntegral Y₀ ∧
      GeometricallyIntegral π₀ := by
  obtain ⟨S,hAffine,hFP,_hNoeth,Z,_hNoethZ,pA,hProper,hFPA,a,b,H⟩ :=
    π.exists_isPullback_over_finitePresentation_of_isProper
  let _ : IsAffine S := hAffine
  let _ : LocallyOfFinitePresentation (terminal.from S) := hFP
  let _ : IsProper pA := hProper
  let _ : LocallyOfFinitePresentation pA := hFPA
  obtain ⟨k₀,g,a₀,p₀,hCount,hClosed,hS,_hB,H₁,_hF,hbase₀,hMarks,hInject,hProper₀,
    hSmooth,hIntegral,hGeom,hDim'⟩ :=
    actual_native_original_countable_marked_field_model K pA b π a H ι p hbase s hs
  let _ : IsAlgClosed k₀ := hClosed
  let _ : Smooth (pullback.snd pA g) := hSmooth
  let _ : IsIntegral (pullback pA g) := hIntegral
  have hRelDim : SmoothOfRelativeDimension 2 (pullback.snd pA g) :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
      (pullback.snd pA g) (hDim'.symm.trans hDim)
  have hIn : Function.Injective p := by
    intro i j hij
    exact hDistinct (congrArg (fun f : Spec (.of K) ⟶ Y => f (⊥ : PrimeSpectrum K)) hij)
  have hDistinct₀ : Function.Injective (fun i => p₀ i (⊥ : PrimeSpectrum k₀)) := by
    intro i j hij
    have he : (IsLocalRing.closedPoint k₀ : PrimeSpectrum k₀) = ⊥ := Subsingleton.elim _ _
    have hij' : p₀ i (IsLocalRing.closedPoint k₀) = p₀ j (IsLocalRing.closedPoint k₀) := by
      rw [he]
      exact hij
    exact hInject hIn (ext_of_apply_closedPoint_eq (pullback.snd pA g) (hbase₀ i) (hbase₀ j) hij')
  exact ⟨k₀,pullback pA g,pullback.snd pA g,a₀,p₀,hCount,hClosed,hS,H₁,hbase₀,
    hMarks,hDistinct₀,hProper₀,hRelDim,hIntegral,hGeom⟩

end
end BiranII.NativeOriginalCountableProperSurfaceModel
