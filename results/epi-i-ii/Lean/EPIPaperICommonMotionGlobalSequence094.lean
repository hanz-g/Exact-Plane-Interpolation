import EPIPaperICommonNormalDirectionsLogExact094
import EPIPaperICommonMotionAtlasDifferential094

/-! I 2.6. The exact velocity sequence of the charted blow-down. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry

section
/-! Paper I, Proposition 2.6. Exactness on stalks gives the actual short exact sequence. -/
variable {L M N : X.Modules} (f : L ⟶ M) (r : M ⟶ N)

theorem mono_stalk (inj : ∀ x : X, Function.Injective (f.stalkₗ x)) : Mono f := by
  constructor
  intro Z a b e
  apply morphism_ext
  intro x
  ext z
  have h := congrArg (fun k : Z ⟶ M => k.stalkₗ x) e
  rw [Hom.stalkₗ_comp,Hom.stalkₗ_comp] at h
  exact inj x (LinearMap.congr_fun h z)

/-- Stalk criterion retaining the actual maps of the sequence. -/
theorem exact_velocity [Mono f] [Epi r]
    (ex : ∀ x : X, Function.Exact (f.stalkₗ x) (r.stalkₗ x)) :
    ∃ z : f ≫ r = 0, (ShortComplex.mk f r z).ShortExact := by
  have z : f ≫ r = 0 := by
    apply morphism_ext
    intro x
    rw [Hom.stalkₗ_comp,Hom.stalkₗ_zero]
    exact LinearMap.ext fun v => (ex x _).mpr ⟨v,rfl⟩
  let g := kernel.lift r f z
  have hg : g ≫ kernel.ι r = f := kernel.lift_ι _ _ _
  have : Mono g := mono_of_mono_fac hg
  have : Epi g := by
    apply epi_of_stalk
    intro x u
    have zero : r.stalkₗ x ((kernel.ι r).stalkₗ x u) = 0 := by
      rw [← LinearMap.comp_apply,← Hom.stalkₗ_comp,kernel.condition,Hom.stalkₗ_zero]
      rfl
    obtain ⟨v,hv⟩ := (ex x _).mp zero
    refine ⟨v,(kernel.ι r).stalkₗ_injective_of_mono x ?_⟩
    rw [← LinearMap.comp_apply,← Hom.stalkₗ_comp,hg]
    exact hv
  have : IsIso g := isIso_of_mono_of_epi _
  let eg : L ≅ kernel r := asIso g
  let e : ShortComplex.mk f r z ≅ ShortComplex.kernelSequence r :=
    ShortComplex.isoMk eg (Iso.refl M) (Iso.refl N)
      (hg.trans (Category.comp_id f).symm) ((Category.id_comp r).trans (Category.comp_id r).symm)
  exact ⟨z,ShortComplex.shortExact_of_iso e.symm (TauCeti.kernelSequence_shortExact r)⟩
end

section
/-! Paper I, Proposition 2.6. Exceptional logarithmic exact sequence for the charted blow-down. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (π : X ⟶ Y) {ι : Type*} (E : ι → X.IdealSheafData)
  (a : axesOn E (baseForms K π))

/-- The blow-down is an open immersion locally off the exceptional
locus and has the usual two-coordinate charts over the centres. -/
structure BlowupAtlas : Prop where
  away : ∀ x : X, (∀ i, x ∉ Set.range (E i).subschemeι) → openAt π x
  charts : ∀ (i : ι) (y : (E i).subscheme), Nonempty (PointChart K π E a i y)

variable (B : BlowupAtlas K π E a)
include B

theorem point_crossing (i : ι) (y : (E i).subscheme) :
    CrossingsAt K E ((E i).subschemeι y) := by
  obtain ⟨p⟩ := B.charts i y
  refine ⟨p.top,fun _ => 0,fun j l _ => Subtype.ext ?_,?_⟩
  · exact (p.unique j.val j.property).trans (p.unique l.val l.property).symm
  · rintro ⟨j,hj⟩
    have t := p.unique j hj
    subst j
    exact ⟨p.s,p.generator,p.dx⟩

variable [Fintype ι] [HasBiproduct (branches E)]
  [(X.relativeDifferentials K).IsFinitePresentation]

theorem exceptional_log_sequence (h : ∀ i, (E i).IsEffectiveCartier) :
    (logSequence K E).ShortExact := by
  let : ∀ i, (conormal (E i)).IsFinitePresentation := fun i => conormal_finite (h i)
  have : Epi (normalSum K E) := by
    apply epi_of_stalk
    intro x
    by_cases hx : ∃ i, x ∈ Set.range (E i).subschemeι
    · obtain ⟨i,y,rfl⟩ := hx
      exact stalk_surjective K E _ (point_crossing K π E a B i y)
    · intro z
      exact ⟨0,biproduct_stalk_ext (branches E) x _ _ fun j =>
        (outside (E j).subschemeι (normal (E j)) x (not_exists.mp hx j)).elim _ _⟩
  exact TauCeti.kernelSequence_shortExact _
end

section
/-! Paper I, Proposition 2.6. The global velocity sequence on the blowup of distinct points. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (π : X ⟶ Y) {ι : Type*} (E : ι → X.IdealSheafData)
  (a : axesOn E (baseForms K π))
variable [π.IsOver (Spec (.of K))] [(baseForms K π).IsFinitePresentation]
  [(X.relativeDifferentials K).IsFinitePresentation]
  (B : BlowupAtlas K π E a)

abbrev fieldMap : tangent K X ⟶ functional (baseForms K π) :=
  transposeMap (cotangentMap K π)

include B

theorem fieldMap_mono [IsIntegral X] : Mono (fieldMap K π) := by
  apply mono_stalk
  intro x
  by_cases hx : ∃ i, x ∈ Set.range (E i).subschemeι
  · obtain ⟨i,y,rfl⟩ := hx
    exact point_injective K π E a i y (B.charts i y).some
  exact (transpose_bijective _ x (open_differential K π x (B.away x (not_exists.mp hx)))).1

variable [Fintype ι] [HasBiproduct (branches E)] [HasBiproduct (slots E)]
  [∀ j, ((Scheme.Modules.pullback (E j).subschemeι).obj (baseForms K π)).IsFinitePresentation]

theorem velocity_exact (h : ∀ i, (E i).IsEffectiveCartier) (x : X) :
    Function.Exact (((logSequence K E).f ≫ fieldMap K π).stalkₗ x)
      ((sample E a).stalkₗ x) := by
  by_cases hx : ∃ i, x ∈ Set.range (E i).subschemeι
  · obtain ⟨i,y,rfl⟩ := hx
    let : ∀ i, (conormal (E i)).IsFinitePresentation := fun i => conormal_finite (h i)
    exact point_kernel K π E a i y (B.charts i y).some
  · have off := not_exists.mp hx
    have s := (transpose_bijective _ x (open_differential K π x (B.away x off))).2
    intro z
    refine ⟨fun _ => ?_,fun _ => (no_slots E x off).elim _ _⟩
    obtain ⟨v,hv⟩ := s z
    obtain ⟨t,ht⟩ := log_away K x E off v
    refine ⟨t,?_⟩
    exact (LinearMap.congr_fun (Hom.stalkₗ_comp (logSequence K E).f (fieldMap K π) x) t).trans
      ((congrArg ((fieldMap K π).stalkₗ x) ht).trans hv)

theorem velocity_sequence [IsIntegral X] (h : ∀ i, (E i).IsEffectiveCartier) :
    ∃ z : ((logSequence K E).f ≫ fieldMap K π) ≫ sample E a = 0,
      (ShortComplex.mk ((logSequence K E).f ≫ fieldMap K π) (sample E a) z).ShortExact := by
  have : Epi (sample E a) := by
    refine sample_epi E a fun i y => ?_
    obtain ⟨p⟩ := B.charts i y
    exact ⟨p.unique,p.base,p.axes⟩
  have : Mono ((logSequence K E).f ≫ fieldMap K π) :=
    mono_comp' (exceptional_log_sequence K π E a B h).mono_f (fieldMap_mono K π E a B)
  exact exact_velocity _ _ (velocity_exact K π E a B h)
end

end
end EPI.Incidence.PlaneMotion
