import EPIPaperICommonFastModelSignedCorrections
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import BiranIINativeDisjointWeightedClosedLineCRT

/-! I, §7.2. Matching line bundle generators across a closed intersection admitting a retraction. -/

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
/-! I, §7.2. Nonvanishing read on actual closed restrictions. -/
variable (B : InvertibleSheaf X)

/-- The ordinary non-vanishing locus of a section written on the
pushforward of a closed pullback. -/
def locus (i : Y ⟶ X) (s : Γ(nativePushPullLine i B.obj,⊤)) : Y.Opens :=
  ((Scheme.Modules.pullback i).obj B.obj).nonvanishingLocus (show
    Γ((Scheme.Modules.pullback i).obj B.obj,⊤) from s)

theorem unit_locus (i : Y ⟶ X) (s : Γ(B.obj,⊤)) :
    locus B i ((nativePushPullLineUnit i B.obj).app ⊤ s) =
      i ⁻¹ᵁ B.obj.nonvanishingLocus s := by
  exact i.nonvanishingLocus_pullbackSections (M:=B.obj) s

theorem triangle_locus (i : Y ⟶ X) (f : Z ⟶ Y) (j : Z ⟶ X)
    (e : f ≫ i = j) (s : Γ(nativePushPullLine i B.obj,⊤)) :
    locus B j ((nativePushPullLineRestrictionOfTriangle i f j e B.obj).app ⊤ s) =
      f ⁻¹ᵁ locus B i s := by
  subst j
  let M := (Scheme.Modules.pullback i).obj B.obj
  let c : (Scheme.Modules.pullback f).obj M ≅ (Scheme.Modules.pullback (f ≫ i)).obj B.obj :=
    (pullbackComp f i).app B.obj
  let z : Γ(M,⊤) := s
  change ((Scheme.Modules.pullback (f ≫ i)).obj B.obj).nonvanishingLocus
    (c.hom.app ⊤ ((nativePushPullLineUnit f M).app ⊤ z)) =
    f ⁻¹ᵁ M.nonvanishingLocus z
  refine (nonvanishingLocus_hom_app c (show Γ((Scheme.Modules.pullback f).obj M,⊤) from
    (nativePushPullLineUnit f M).app ⊤ z)).trans ?_
  exact unit_locus (lineOn i B) f z

theorem restriction_locus (h : I ≤ J) (s : Γ(nativePushPullLine I.subschemeι B.obj,⊤)) :
    locus B J.subschemeι ((actualClosedLineRestriction h B.obj).app ⊤ s) =
      inclusion h ⁻¹ᵁ locus B I.subschemeι s :=
  triangle_locus B _ _ _ (inclusion_subschemeι h) s
end

section
/-! I, §7.2. Lift a matching pair by the existing finite closed equalizer. -/
variable (B : InvertibleSheaf X)
open EPI.ActualOpenDualFrame
open BiranII.NativeClosedFramedLineGlobalEqualizer BiranII.NativeFiniteSchematicUnionLineSectionsInputs

theorem glue_pair (x : Γ(nativePushPullLine I.subschemeι B.obj,⊤))
    (y : Γ(nativePushPullLine J.subschemeι B.obj,⊤))
    (h : (actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) B.obj).app ⊤ x =
      (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) B.obj).app ⊤ y) :
    ∃ z : Γ(nativePushPullLine (I ⊓ J).subschemeι B.obj,⊤),
      (actualClosedLineRestriction (show I ⊓ J ≤ I from inf_le_left) B.obj).app ⊤ z = x ∧
      (actualClosedLineRestriction (show I ⊓ J ≤ J from inf_le_right) B.obj).app ⊤ z = y := by
  have m : HasNativeCofinalFrames B.obj := by
    intro U p hp
    obtain ⟨V,_,hv,hvu,hV⟩ := Scheme.Modules.exists_isAffineOpen_mem_trivialization_le B.obj hp
    exact ⟨V,hvu,hv,hV⟩
  let f : Unit → X.IdealSheafData := fun _ => J
  have e : Pairwise (fun i j => f i ⊔ f j = ⊤) := fun _ _ n =>
    (n (Subsingleton.elim _ _)).elim
  obtain ⟨z,hz,_⟩ := (actual_closed_finite_framed_line_global_equalizer I f e B.obj
    (actual_native_cofinal_closed_frame_inputs B.obj m) ⊤ x (fun _ => y)).mp (fun _ => h)
  suffices ∀ T : X.IdealSheafData, T = I ⊓ J → ∀ a : T ≤ I, ∀ b : T ≤ J,
      ∃ z : Γ(nativePushPullLine T.subschemeι B.obj,⊤),
        (actualClosedLineRestriction a B.obj).app ⊤ z = x ∧
        (actualClosedLineRestriction b B.obj).app ⊤ z = y from
    this _ rfl inf_le_left inf_le_right
  intro T eq
  have et : T = I ⊓ ⨅ i, f i := by rw [eq];simp [f]
  clear eq
  subst T
  exact fun _ _ => ⟨z,hz.1,hz.2 ()⟩
end

section
/-! I, §7.2. Lift an invertible frame along a retracted intersection. -/
variable (B : InvertibleSheaf X)

theorem frame_lift (f : Y ⟶ X) (π : X ⟶ Y) (w : f ≫ π = 𝟙 _)
    (h : LineBundleClass.mk B = 1) (t : Γ(nativePushPullLine f B.obj,⊤))
    (v : locus B f t = ⊤) :
    ∃ s : Γ(B.obj,⊤), B.obj.nonvanishingLocus s = ⊤ ∧
      (nativePushPullLineUnit f B.obj).app ⊤ s = t := by
  obtain ⟨z,hz⟩ := B.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mp h
  obtain ⟨s,hs,u⟩ := exists_pullbackSectionsLE_eq_of_le_nonvanishingLocus w
    (W:=⊤) (by simp) (L:=B.obj) (t:=z) hz.ge (σ:=t) v.ge
  refine ⟨s,top_unique hs,?_⟩
  refine Eq.trans ?_ u
  let a : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ π ⁻¹ᵁ ⊤ := le_rfl
  refine Eq.trans ?_ (Scheme.Hom.pullbackSectionsLE_apply f B.obj _ _ a s).symm
  change (nativePushPullLineUnit f B.obj).app ⊤ s =
    ((Scheme.Modules.pullback f).obj B.obj).presheaf.map (𝟙 (Opposite.op (⊤ : Y.Opens)))
      (f.pullbackSections B.obj ⊤ s)
  erw [CategoryTheory.Functor.map_id]
  rfl

theorem triangle_frame (i : Y ⟶ X) (f : Z ⟶ Y) (j : Z ⟶ X)
    (e : f ≫ i = j) (π : Y ⟶ Z) (w : f ≫ π = 𝟙 _)
    (h : LineBundleClass.pullback i (LineBundleClass.mk B) = 1)
    (s : Γ(nativePushPullLine j B.obj,⊤)) (v : locus B j s = ⊤) :
    ∃ t : Γ(nativePushPullLine i B.obj,⊤), locus B i t = ⊤ ∧
      (nativePushPullLineRestrictionOfTriangle i f j e B.obj).app ⊤ t = s := by
  subst j
  let M := (Scheme.Modules.pullback i).obj B.obj
  let c : (Scheme.Modules.pullback f).obj M ≅ (Scheme.Modules.pullback (f ≫ i)).obj B.obj :=
    (pullbackComp f i).app B.obj
  let u : Γ((Scheme.Modules.pullback (f ≫ i)).obj B.obj,⊤) := s
  rw [pullback_mk] at h
  obtain ⟨z,hz,r⟩ := frame_lift (lineOn i B) f π w h (c.inv.app ⊤ u)
    ((nonvanishingLocus_hom_app c.symm u).trans v)
  refine ⟨z,hz,?_⟩
  change c.hom.app ⊤ ((nativePushPullLineUnit f (lineOn i B).obj).app ⊤ z) = u
  rw [r,← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,c.inv_hom_id]
  rfl
end

section
/-! I, §7.2. Triviality in terms of frames on two closed subschemes. -/
variable (B : InvertibleSheaf X)

theorem frame_iff (i : Y ⟶ X) :
    LineBundleClass.pullback i (LineBundleClass.mk B) = 1 ↔
    ∃ t : Γ(nativePushPullLine i B.obj,⊤), locus B i t = ⊤ := by
  rw [pullback_mk]
  exact (lineOn i B).mk_eq_one_iff_exists_nonvanishingLocus_eq_top

theorem covers_inf (U : (I ⊓ J).subscheme.Opens)
    (u : inclusion (show I ⊓ J ≤ I from inf_le_left) ⁻¹ᵁ U = ⊤)
    (v : inclusion (show I ⊓ J ≤ J from inf_le_right) ⁻¹ᵁ U = ⊤) : U = ⊤ := by
  let T := I ⊓ J
  have b (P : X.IdealSheafData) (h : T ≤ P) (hp : inclusion h ⁻¹ᵁ U = ⊤) (x : T.subscheme)
      (t : T.subschemeι x ∈ (P.support : Set X)) : x ∈ U := by
    rw [← P.range_subschemeι] at t
    obtain ⟨y,e⟩ := t
    have q : inclusion h y = x := T.subschemeι.isClosedEmbedding.injective
      ((congrArg (fun f : P.subscheme ⟶ X => f y) (inclusion_subschemeι h)).trans e)
    rw [← q]
    exact hp.ge (Set.mem_univ y)
  apply top_unique
  intro x _
  have m : T.subschemeι x ∈ (T.support : Set X) := by
    rw [← T.range_subschemeι];exact Set.mem_range_self _
  have l : I * J ≤ T := fun _ => Ideal.mul_le_inf
  exact Or.elim (support_antitone l m) (b I inf_le_left u x) (b J inf_le_right v x)
end

section
/-! I, §7.2. Glue trivializations over a split intersection or disjoint union. -/
/-- A single rational attachment supplies the requisite retraction.
The same gluing statement includes disjoint components. -/
theorem glue_frames (T : LineBundleClass X)
    (a : LineBundleClass.pullback I.subschemeι T = 1)
    (b : LineBundleClass.pullback J.subschemeι T = 1)
    (r : I ⊔ J = ⊤ ∨ ∃ π : J.subscheme ⟶ (I ⊔ J).subscheme,
      inclusion (show J ≤ I ⊔ J from le_sup_right) ≫ π = 𝟙 _) :
    LineBundleClass.pullback (I ⊓ J).subschemeι T = 1 := by
  obtain ⟨B,rfl⟩ := LineBundleClass.mk_surjective T
  obtain ⟨x,hx⟩ := (frame_iff B _).mp a
  let f := inclusion (show J ≤ I ⊔ J from le_sup_right)
  let z := (actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) B.obj).app ⊤ x
  have t : ∃ y : Γ(nativePushPullLine J.subschemeι B.obj,⊤), locus B J.subschemeι y = ⊤ ∧
      (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) B.obj).app ⊤ y = z := by
    rcases r with e|⟨π,w⟩
    · obtain ⟨y,hy⟩ := (frame_iff B _).mp b
      have u : Subsingleton Γ(nativePushPullLine (I ⊔ J).subschemeι B.obj,⊤) := by
        rw [e]
        let i := (⊤ : X.IdealSheafData).subschemeι
        let M := (Scheme.Modules.pullback i).obj B.obj
        refine ⟨fun s t => ?_⟩
        change (show Γ(M,⊤) from s) = (show Γ(M,⊤) from t)
        exact TopCat.Presheaf.IsSheaf.section_ext M.isSheaf (fun x _ => isEmptyElim x)
      exact ⟨y,hy,u.elim _ _⟩
    apply triangle_frame B J.subschemeι f _ (inclusion_subschemeι _) π w b z
    unfold z
    rw [restriction_locus,hx,Scheme.Hom.preimage_top]
  obtain ⟨y,hy,w⟩ := t
  obtain ⟨s,hs,ht⟩ := glue_pair B x y w.symm
  apply (frame_iff B _).mpr
  refine ⟨s,covers_inf _ ?_ ?_⟩
  · rw [← restriction_locus,hs,hx]
  rw [← restriction_locus,ht,hy]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
