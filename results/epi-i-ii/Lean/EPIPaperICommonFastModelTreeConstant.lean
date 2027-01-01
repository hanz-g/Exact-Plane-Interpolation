import EPIPaperICommonFastModelSteinModel

/-! I, §7.1. Constants on trees of projective lines. An affine chart contracts a tree to its rational point. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. Functions on a schematic union are detected on the two closed pieces. -/
theorem ker_sections [QuasiCompact j] (U : X.Opens) (s : Γ(X,U)) (h : j.app U s = 0) :
    s ∈ j.ker.sections U := by
  refine mem_sections_of_forall_affineOpens fun V i => ?_
  rw [j.ker_apply V,RingHom.mem_ker]
  change j.app V (X.presheaf.map i.op s) = 0
  rw [← ConcreteCategory.comp_apply,Scheme.Hom.naturality,ConcreteCategory.comp_apply,h,map_zero]

theorem union_ext (i : Y ⟶ X) (l : Z ⟶ X) [QuasiCompact i] [QuasiCompact l]
    (w : i.ker ⊓ l.ker = ⊥) (U : X.Opens) {s t : Γ(X,U)}
    (h : i.app U s = i.app U t) (k : l.app U s = l.app U t) : s = t := by
  have a : s-t ∈ (i.ker ⊓ l.ker).sections U := by
    rw [sections_inf]
    exact ⟨ker_sections i U _ (by rw [_root_.map_sub,h,sub_self]),
      ker_sections l U _ (by rw [_root_.map_sub,k,sub_self])⟩
  rw [w,sections_bot,Ideal.mem_bot] at a
  exact sub_eq_zero.mp a

theorem union_piece :
    (inclusion (show I ⊓ J ≤ I from inf_le_left)).ker ⊓
      (inclusion (show I ⊓ J ≤ J from inf_le_right)).ker = ⊥ := by
  rw [← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 (I ⊓ J).subscheme)]
  symm
  apply move_union (I ⊓ J).subschemeι
  rw [Category.id_comp,inclusion_subschemeι,inclusion_subschemeι,ker_subschemeι,
    ker_subschemeι,ker_subschemeι]
end

section
/-! I, §7.1. Matching constants at a single rational point. -/
variable [X.Over (Spec (.of K))]

theorem Junction.point (w : Junction K I J) :
    ∃ q : Spec (.of K) ⟶ (I ⊔ J).subscheme,
      q ≫ (I ⊔ J).subschemeι ≫ X ↘ Spec (.of K) = 𝟙 _ := by
  obtain ⟨q,hq,e,he⟩ := w
  let t := IsClosedImmersion.lift q.ker.subschemeι q (by rw [ker_subschemeι])
  have z : t ≫ q.ker.subschemeι = q := IsClosedImmersion.lift_fac _ _ _
  refine ⟨t ≫ e.inv,?_⟩
  rw [← inclusion_subschemeι (show J ≤ I ⊔ J from le_sup_right),← he,
    Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,z]
  exact hq

theorem union_constant (π : X ⟶ S) (i : Y ⟶ X) (l : Z ⟶ X)
    [QuasiCompact i] [QuasiCompact l] (w : i.ker ⊓ l.ker = ⊥)
    (r : S ⟶ Y) (s : S ⟶ Z) (e : r ≫ i = s ≫ l) (a : r ≫ i ≫ π = 𝟙 _)
    (b : Function.Surjective (i ≫ π).appTop) (c : Function.Surjective (l ≫ π).appTop) :
    Function.Surjective π.appTop := by
  intro x
  obtain ⟨y,hy⟩ := b (i.appTop x)
  obtain ⟨z,hz⟩ := c (l.appTop x)
  have at_point {U : Scheme.{u}} (v : S ⟶ U) (j : U ⟶ X) (d : v ≫ j ≫ π = 𝟙 _)
      {u : Γ(S,⊤)} (h : (j ≫ π).appTop u = j.appTop x) :
      (v ≫ j).appTop x = u := by
    rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,← h,← ConcreteCategory.comp_apply,
      ← Scheme.Hom.comp_appTop,d,Scheme.Hom.id_appTop,ConcreteCategory.id_apply]
  have k : y = z := by
    rw [← at_point r i a hy,e]
    exact at_point s l (by rw [← Category.assoc,← e,Category.assoc,a]) hz
  subst z
  refine ⟨y,union_ext i l w ⊤ ?_ ?_⟩
  · rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply] at hy
    exact hy
  rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply] at hz
  exact hz
end

section
/-! I, §7.1. Constant functions on a rational tree and factorization into an affine chart. -/
variable [X.Over (Spec (.of K))]

theorem RationalLine.functions (r : RationalLine K I) :
    Function.Surjective (I.subschemeι ≫ X ↘ Spec (.of K)).appTop := by
  obtain ⟨e,he⟩ := r
  rw [← he,Scheme.Hom.comp_appTop]
  have : IsIso e.hom.appTop := by
    change IsIso (Scheme.Γ.map e.hom.op)
    infer_instance
  have := projectiveLine.isIso_appTop_over K
  exact (ConcreteCategory.bijective_of_isIso _).surjective

theorem Tree.functions (r : Tree K I) :
    Function.Surjective (I.subschemeι ≫ X ↘ Spec (.of K)).appTop := by
  induction r with
  | first h => exact h.functions
  | @grow I J _ h w ih =>
    obtain ⟨q,hq⟩ := w.point
    refine union_constant _ _ _ union_piece
      (q ≫ inclusion (show I ≤ I ⊔ J from le_sup_left))
      (q ≫ inclusion (show J ≤ I ⊔ J from le_sup_right)) ?_ ?_ ?_ ?_
    · rw [← cancel_mono (I ⊓ J).subschemeι]
      simp only [Category.assoc,inclusion_subschemeι]
    · simp only [Category.assoc,inclusion_subschemeι_assoc]
      exact hq
    · rw [inclusion_subschemeι_assoc]
      exact ih
    rw [inclusion_subschemeι_assoc]
    exact h.functions

theorem factor_point (π : Y ⟶ S) (a : Function.Surjective π.appTop)
    (p : S ⟶ Y) (w : p ≫ π = 𝟙 _) [IsAffine Z] (f : Y ⟶ Z) :
    f = π ≫ p ≫ f := by
  apply AlgebraicGeometry.ext_of_isAffine
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop]
  ext x
  obtain ⟨b,hb⟩ := a (f.appTop x)
  simp only [ConcreteCategory.comp_apply,← hb]
  apply congrArg (fun a => π.appTop a)
  rw [← ConcreteCategory.comp_apply,← Scheme.Hom.comp_appTop,w,Scheme.Hom.id_appTop,
    ConcreteCategory.id_apply]
end

section
/-! I, §7.1. A tree avoiding the marked section lands in a single affine chart. -/
theorem in_affine_chart (π : Y ⟶ S) (a : Function.Surjective π.appTop)
    (p : S ⟶ Y) (w : p ≫ π = 𝟙 _) (f : Y ⟶ Z)
    {U : Z.Opens} (u : IsAffineOpen U) (v : ∀ t : Y, f t ∈ U) : f = π ≫ p ≫ f := by
  let h : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    exact v t
  let g := IsOpenImmersion.lift U.ι f h
  have k : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine U := u
  simpa only [Category.assoc,k] using congrArg (fun m => m ≫ U.ι) (factor_point π a p w g)

theorem off_section (σ : Z ⟶ X) [IsClosedImmersion σ] (t : X ⟶ S)
    (l : C ⟶ X) (R : S.IdealSheafData) (e : R ≤ (l ≫ t).ker)
    (d : R.comap (σ ≫ t) = ⊤) (z : C) : l z ∈ σ.ker.support.compl := by
  change l z ∉ (σ.ker.support : Set X)
  rw [σ.support_ker,σ.isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨w,hw⟩
  have h : w ∈ (R.comap (σ ≫ t)).support := by
    rw [support_comap]
    change t (σ w) ∈ R.support
    rw [hw]
    exact support_antitone e ((l ≫ t).range_subset_ker_support ⟨_,rfl⟩)
  rw [d,support_top] at h
  exact h
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
