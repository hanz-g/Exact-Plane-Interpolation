import EPIPaperIActualNativeSmoothTraitHorizontalSection
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Distinct prescribed closed points of the same complete-trait family
give disjoint actual horizontal sections, including all thickened sections.
The original labels, affine charts and residue arrows are retained. -/
namespace EPI.NativeSmoothTraitHorizontalSection
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_sections_disjoint_of_distinct_closedPoint
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of R)) [IsSeparated p]
    (s t : Spec (CommRingCat.of R) ⟶ X)
    (hs : s ≫ p = 𝟙 _) (ht : t ≫ p = 𝟙 _)
    (hne : s (IsLocalRing.closedPoint R) ≠ t (IsLocalRing.closedPoint R)) :
    Disjoint (Set.range s) (Set.range t) ∧
    ∀ m n : ℕ, s.ker ^ m ⊔ t.ker ^ n = ⊤ ∧
      (s.ker ^ m).comap (t.ker ^ n).subschemeι = ⊤ := by
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  have : IsClosedImmersion t := t.isClosedImmersion_of_comp_eq_id ht
  let c : ↥(Spec (CommRingCat.of R)) := IsLocalRing.closedPoint R
  have hsread (x : ↥(Spec (CommRingCat.of R))) : p (s x) = x := by
    have e := congrArg (fun g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) => g x) hs
    change p (s x) = x at e
    exact e
  have htread (x : ↥(Spec (CommRingCat.of R))) : p (t x) = x := by
    have e := congrArg (fun g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) => g x) ht
    change p (t x) = x at e
    exact e
  have hRange : Disjoint (Set.range s) (Set.range t) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hsp : x ⤳ c := IsLocalRing.specializes_closedPoint x
    have hc : s c ∈ Set.range t :=
      (hsp.map s.continuous).mem_closed t.isClosedEmbedding.isClosed_range hx
    obtain ⟨y,hy⟩ := hc
    have hEq : y = c := (htread y).symm.trans ((congrArg p hy).trans (hsread c))
    exact hne (hy.symm.trans (congrArg t hEq))
  have hS : (s.ker.support : Set X) = Set.range s := by
    rw [Scheme.Hom.support_ker,s.isClosedEmbedding.isClosed_range.closure_eq]
  have hT : (t.ker.support : Set X) = Set.range t := by
    rw [Scheme.Hom.support_ker,t.isClosedEmbedding.isClosed_range.closure_eq]
  refine ⟨hRange,?_⟩
  intro m n
  have hSup : s.ker ^ m ⊔ t.ker ^ n = ⊤ := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [sup_eq_top_iff_disjoint_support,support_pow _ _ hm,support_pow _ _ hn,disjoint_iff]
    apply bot_unique
    intro x hx
    have h₁ : x ∈ (s.ker.support : Set X) := hx.1
    have h₂ : x ∈ (t.ker.support : Set X) := hx.2
    rw [hS] at h₁
    rw [hT] at h₂
    exact ((Set.disjoint_left.mp hRange) h₁ h₂).elim
  let J := t.ker ^ n
  let j := J.subschemeι
  have hJ : J.comap j = ⊥ :=
    (J.le_ker_iff_comap_eq_bot j).mp J.ker_subschemeι.ge
  have h := congrArg (fun I : X.IdealSheafData => I.comap j) hSup
  change (s.ker ^ m ⊔ J).comap j = (⊤ : X.IdealSheafData).comap j at h
  refine ⟨hSup,?_⟩
  change (s.ker ^ m).comap j = ⊤
  simpa only [comap_sup,hJ,sup_bot_eq,comap_top] using h

theorem actual_native_distinct_smooth_trait_sections
    (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of (PowerSeries k))) [IsSeparated p]
    {ι : Type*} [Fintype ι]
    (U : ι → X.Opens) [∀ i, IsAffine (U i).toScheme]
    [∀ i, SmoothOfRelativeDimension 1 ((U i).ι ≫ p)]
    (q : ∀ i, Spec (CommRingCat.of k) ⟶ (U i).toScheme)
    (hq : ∀ i, q i ≫ (U i).ι ≫ p =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)))
    (hDistinct : Function.Injective (fun i =>
      (q i ≫ (U i).ι) (IsLocalRing.closedPoint k))) :
    ∃ l : ∀ i, Spec (CommRingCat.of (PowerSeries k)) ⟶ (U i).toScheme,
      (∀ i, Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l i = q i) ∧
      let T := fun i => l i ≫ (U i).ι
      (∀ i, T i ≫ p = 𝟙 _ ∧ Set.range (T i) ⊆ U i ∧ (T i).ker.IsRelativeEffectiveCartier p) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (T i)) (Set.range (T j)) ∧
        ∀ m n : ℕ, (T i).ker ^ m ⊔ (T j).ker ^ n = ⊤ ∧
          ((T i).ker ^ m).comap ((T j).ker ^ n).subschemeι = ⊤) ∧
      ∀ d : ι → ℕ, (∏ i, (T i).ker ^ d i).IsRelativeEffectiveCartier p := by
  classical
  let S := Spec (CommRingCat.of (PowerSeries k))
  let c : Spec (CommRingCat.of k) ⟶ S :=
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k))
  have hL (i : ι) := actual_native_smooth_trait_horizontal_section k p (U i) (q i) (hq i)
  let l : ∀ i, S ⟶ (U i).toScheme := fun i => Classical.choose (hL i)
  let T : ι → (S ⟶ X) := fun i => l i ≫ (U i).ι
  have hRead (i : ι) : c ≫ l i = q i ∧ T i ≫ p = 𝟙 _ ∧
      Set.range (T i) ⊆ U i ∧ (T i).ker.IsRelativeEffectiveCartier p :=
    Classical.choose_spec (hL i)
  have hRed (i : ι) : c ≫ T i = q i ≫ (U i).ι := by
    change c ≫ l i ≫ (U i).ι = q i ≫ (U i).ι
    rw [← Category.assoc,(hRead i).1]
  have hc : c (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint (PowerSeries k) := by
    have : IsLocalHom (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k))).hom :=
      IsLocalHom.of_surjective _ (fun x => ⟨PowerSeries.C x,PowerSeries.constantCoeff_C _⟩)
    exact Spec_closedPoint
  have hSpecial (i : ι) : T i (IsLocalRing.closedPoint (PowerSeries k)) =
      (q i ≫ (U i).ι) (IsLocalRing.closedPoint k) := by
    have e := congrArg (fun f : Spec (CommRingCat.of k) ⟶ X =>
      f (IsLocalRing.closedPoint k)) (hRed i)
    change T i (c (IsLocalRing.closedPoint k)) = _ at e
    rw [hc] at e
    exact e
  refine ⟨l, (fun i => (hRead i).1), (fun i => (hRead i).2), ?_,?_⟩
  · intro i j hij
    have hn : T i (IsLocalRing.closedPoint (PowerSeries k)) ≠
        T j (IsLocalRing.closedPoint (PowerSeries k)) := by
      intro h
      exact hij (hDistinct ((hSpecial i).symm.trans (h.trans (hSpecial j))))
    exact actual_native_sections_disjoint_of_distinct_closedPoint p (T i) (T j)
      (hRead i).2.1 (hRead j).2.1 hn
  · intro d
    exact TauCeti.isRelativeEffectiveCartier_prod (s:=Finset.univ)
      (fun i _ => TauCeti.isRelativeEffectiveCartier_pow (hRead i).2.2.2 (d i))

end
end EPI.NativeSmoothTraitHorizontalSection
