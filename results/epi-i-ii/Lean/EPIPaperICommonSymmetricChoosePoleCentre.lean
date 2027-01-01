import EPIPaperICommonSymmetricMovingZeroInPencils
import EPIPaperICommonSymmetricTwelvePolePresentation

/-! A single adapted pole keeps jet separation and base point freeness at any good centre -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules

section
/-! Functoriality of the quotient and cancellation on twisted sections -/
variable (f : W ⟶ V) (k : A ⟶ V) (a : W ⟶ A)

theorem map_twisted_app (w : a ≫ k = f) (s : Γ(W ⊗ J.sheaf,⊤)) :
    (k ▷ J.sheaf).app ⊤ ((a ▷ J.sheaf).app ⊤ s) = (f ▷ J.sheaf).app ⊤ s := by
  let F := tensorRight J.sheaf
  exact congrArg (fun m : W ⊗ J.sheaf ⟶ V ⊗ J.sheaf => m.app ⊤ s)
    ((F.map_comp a k).symm.trans (congrArg F.map w))

theorem cancel_twisted_app (e : W ≅ A) (s : Γ(W ⊗ J.sheaf,⊤)) :
    (e.inv ▷ J.sheaf).app ⊤ ((e.hom ▷ J.sheaf).app ⊤ s) = s := by
  rw [map_twisted_app (𝟙 W) _ _ e.hom_inv_id]
  exact congrArg (fun m : W ⊗ J.sheaf ⟶ W ⊗ J.sheaf => m.app ⊤ s)
    ((tensorRight J.sheaf).map_id W)
end

section
/-! Jet separation in a pole presentation of a good extension -/
include P in
theorem separated_of_iso (f : W ⟶ V) (e : W ≅ (D.along b).E)
    (w : e.hom ≫ (D.along b).p = f)
    (u : IsIso ((Scheme.Modules.pullback J.subschemeι).map D.i))
    (a : movingZeroRanks K I J f) : separatedJets D b I J := by
  rintro y h m l n
  obtain ⟨s,rfl⟩ := pair_lifts P D b y h
  have k := pair_fibre_zero P J.subschemeι D b u s l n
  let t := (e.inv ▷ J.sheaf).app ⊤ s
  have q : e.inv ≫ f = (D.along b).p := by rw [← w,e.inv_hom_id_assoc]
  have mt : t ∈ kernelAt K I J f := by
    rw [mark_on_quotient I f t]
    unfold t
    rw [map_twisted_app _ _ _ q]
    exact m
  have z : (⟨t,mt⟩ : kernelAt K I J f) = 0 := by
    apply a.2.2.2.1
    exact (zero_under_map J.subschemeι (e.inv ▷ J.sheaf) s k).trans (map_zero _).symm
  have zt : t = 0 := congrArg Subtype.val z
  have zs : s = 0 := by
    rw [← cancel_twisted_app e.symm s]
    change (e.hom ▷ J.sheaf).app ⊤ t = 0
    exact (congrArg ((e.hom ▷ J.sheaf).app ⊤) zt).trans (map_zero _)
  subst s
  exact Prod.ext (map_zero _) (map_zero _)
end

section
/-! A pair remains base point free if its second entry is nonzero over the pole -/
include P in
theorem covered_of_iso (f : W ⟶ V) (e : W ≅ (D.along b).E)
    (w : e.hom ≫ (D.along b).p = f)
    (x : kernelAt K I J f) (z : ∀ a : X,
      (X.fromSpecResidueField a).pullbackSections (W ⊗ J.sheaf) ⊤ x.val ≠ 0)
    (d : ∀ a : X, let g := X.fromSpecResidueField a
      IsIso ((Scheme.Modules.pullback g).map D.i) ∨
      g.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge
        ((f ▷ J.sheaf).app ⊤ x.val) ≠ 0) :
    coveredPair D b I J := by
  let s := (e.hom ▷ J.sheaf).app ⊤ x.val
  have r : (readPair D b J s).2 = (f ▷ J.sheaf).app ⊤ x.val :=
    map_twisted_app _ _ _ w _
  refine ⟨readPair D b J s,pair_matches D b s,?_,?_⟩
  · rw [r]
    exact (mark_on_quotient I f _).mp x.property
  intro a
  let g := X.fromSpecResidueField a
  apply or_iff_not_imp_left.mpr
  intro y h
  rcases d a with i|i
  · have t := pair_fibre_zero P g D b i s (not_ne_iff.mp y) h
    have j := zero_under_map g (e.inv ▷ J.sheaf) s t
    unfold s at j
    rw [cancel_twisted_app] at j
    apply z a
    rw [← g.pullbackSectionsLE_top]
    exact j
  · rw [r] at h
    exact i h
end

section
/-! A quotient detects global twisted sections when the twisted subline has none -/
include P in
theorem quotient_detects (a : ∀ x : Γ(A ⊗ J.sheaf,⊤), x = 0)
    (s : Γ(D.E ⊗ J.sheaf,⊤)) (v : (D.p ▷ J.sheaf).app ⊤ s = 0) : s = 0 := by
  let _ := twist_equiv P
  let F := tensorRight J.sheaf
  have w := D.short.map_of_exact F
  have h := w.exact.map_of_mono_of_preservesKernel (sectionsFunctor (⊤ : X.Opens))
    w.mono_f inferInstance
  obtain ⟨t,z⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h s).mp v
  exact z.symm.trans ((congrArg ((D.i ▷ J.sheaf).app ⊤) (a t)).trans (map_zero _))

theorem no_negative_sections [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of K))] (d : P.toInvertibleSheaf.eulerDegree K < 0)
    (x : Γ((𝟙_ X.Modules) ⊗ J.sheaf,⊤)) : x = 0 := by
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let e := λ_ J.sheaf
  have t : e.hom.app ⊤ x = 0 := by
    by_contra n
    exact (not_le_of_gt d) (P.toInvertibleSheaf.eulerDegree_nonneg_of_ne_zero K _ n)
  have y := congrArg (fun m : (𝟙_ X.Modules) ⊗ J.sheaf ⟶ (𝟙_ X.Modules) ⊗ J.sheaf =>
    m.app ⊤ x) e.hom_inv_id
  exact y.symm.trans ((congrArg (e.inv.app ⊤) t).trans (map_zero _))
end

section
/-! Choice of a rational pole avoiding a marked fibre and the zeros of the quotient -/
open EPI.NativeCurveFinitePointAvoidance EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)

theorem choose_support [IsAlgClosed K] (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (x : kernelAt K I o.ker R.p) (z : ∀ a : X,
      (X.fromSpecResidueField a).pullbackSections (R.E ⊗ o.ker.sheaf) ⊤ x.val ≠ 0) :
    ∃ r : Spec (.of K) ⟶ X, r ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      r (closedPoint K) ≠ o (closedPoint K) ∧
      let g := X.fromSpecResidueField (r (closedPoint K))
      g.pullbackSectionsLE (M.obj ⊗ o.ker.sheaf) ⊤ ⊤ g.preimage_top.ge
        (Scheme.Modules.Hom.app (R.p ▷ o.ker.sheaf) ⊤ x.val) ≠ 0 := by
  classical
  obtain ⟨C,d⟩ : ∃ C : o.ker.IsEffectiveCartier, C.toInvertibleSheaf.eulerDegree K = -1 := by
    simpa only [pow_one,Nat.cast_one] using point_power_degree o h 1
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let L := lineOnTwist M C
  let t : Γ(L.obj,⊤) := Scheme.Modules.Hom.app (R.p ▷ o.ker.sheaf) ⊤ x.val
  have t₀ : t ≠ 0 := by
    intro w
    have e := quotient_detects C R (no_negative_sections (K:=K) C (by rw [d];decide)) x.val w
    apply z (o (closedPoint K))
    rw [e,map_zero]
  let : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) K
  have n : o (closedPoint K) ≠ genericPoint X :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint dim.le).mp
      (Scheme.IsCurveOver.coheight_section_eq_one K h)
  have u : L.obj.nonvanishingLocus t ≠ ⊥ :=
    fun e => t₀ ((nonvanishingLocus_eq_bot_iff t).mp e)
  obtain ⟨r,k,y,v⟩ := actual_native_curve_rational_point_avoid_finite K _ u {o (closedPoint K)}
    (by simpa only [Finset.mem_singleton,forall_eq] using n)
  exact ⟨r,k,by simpa only [Finset.mem_singleton] using v,
    (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero t (Opens.mem_top _)).mp y⟩
end

section
/-! Invertibility tests at the marked point and on all residue fields off a prescribed pole -/
open EPI.NativeCurveFinitePointAvoidance EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)

omit [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem detect_away (hr : r ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (H : (r.ker ^ 12).IsEffectiveCartier)
    (v : ∀ y : Y, g y ≠ r (closedPoint K)) :
    IsIso ((Scheme.Modules.pullback g).map (poleRow H).i) := by
  apply invertible_away H g
  apply (comap_eq_top_iff _ _).mpr
  apply top_unique
  intro y _ c
  have t : g y ∈ ((r.ker ^ 12).support : Set X) := c
  let _ : IsClosedImmersion r := r.isClosedImmersion_of_comp_eq_id hr
  rw [support_pow _ 12 (by decide),Scheme.Hom.support_ker,
    r.isClosedEmbedding.isClosed_range.closure_eq] at t
  obtain ⟨x,w⟩ := t
  exact v y (w.symm.trans (congrArg r (Subsingleton.elim _ _)))

omit [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem detect_at_point (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hr : r ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (H : (r.ker ^ 12).IsEffectiveCartier)
    (v : r (closedPoint K) ≠ o (closedPoint K)) :
    IsIso ((Scheme.Modules.pullback o.ker.subschemeι).map (poleRow H).i) := by
  apply detect_away _ r hr H
  intro y j
  have t : o.ker.subschemeι y ∈ (o.ker.support : Set X) :=
    o.ker.range_subschemeι.subset ⟨y,rfl⟩
  let _ : IsClosedImmersion o := o.isClosedImmersion_of_comp_eq_id h
  rw [Scheme.Hom.support_ker,o.isClosedEmbedding.isClosed_range.closure_eq] at t
  obtain ⟨x,w⟩ := t
  exact v (j.symm.trans (w.symm.trans (congrArg o (Subsingleton.elim _ _))))
end

section
/-! A pole presentation retaining both tests at every good centre -/
open EPI.NativeCurveFinitePointAvoidance EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)

theorem centre_at_pole [IsAlgClosed K]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (v : movingZeroRanks K I o.ker R.p) (n : containsGood K I o.ker R.p) :
    ∃ (r : Spec (.of K) ⟶ X) (H : (r.ker ^ 12).IsEffectiveCartier)
      (b : M.obj ⟶ cokernel (canonicalPole H)), let E := poleRow H
      Subsingleton (Cohomology (E.E ⊗ M.dual.obj) 1) ∧
      R.Same (E.along b) ∧ separatedJets E b I o.ker ∧ coveredPair E b I o.ker := by
  obtain ⟨x,z⟩ := n
  obtain ⟨r,hr,w,y⟩ := choose_support (M:=M) R I o h x z
  obtain ⟨H,t⟩ := high_pole (M:=M) r hr u d
  obtain ⟨b,c⟩ := presentation_of_row (M:=M) R (poleRow H) t
  refine ⟨r,H,b,t,c,?_⟩
  obtain ⟨e,_,k⟩ := c
  have P := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
  refine ⟨separated_of_iso P I _ b R.p e k (detect_at_point o r h hr H w) v,
    covered_of_iso P I _ b R.p e k x z ?_⟩
  intro a
  by_cases f : a = r (closedPoint K)
  · subst a
    exact Or.inr y
  left
  exact detect_away _ r hr H fun i => by rwa [X.fromSpecResidueField_apply]
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
