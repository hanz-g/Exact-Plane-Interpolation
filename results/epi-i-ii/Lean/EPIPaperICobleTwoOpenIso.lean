import Mathlib.AlgebraicGeometry.Gluing

/-! Two actual covers with the same two charts and common intersection
give an isomorphism. This is a thin consumer of the public cover API,
not a new glued scheme. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

private def binaryOpenCover {X X₀ X₁ : Scheme.{u}} (a : X₀ ⟶ X) (b : X₁ ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (h : Set.range a ∪ Set.range b = Set.univ) : X.OpenCover.{0} := by
  let V : Bool → Scheme.{u} := fun j => Bool.rec X₀ X₁ j
  let f : ∀ j, V j ⟶ X := by
    intro j
    cases j
    · exact a
    · exact b
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool V f ?_ ?_
  · intro x
    have hx : x ∈ Set.range a ∪ Set.range b := h.symm ▸ Set.mem_univ x
    rcases hx with ⟨y,hy⟩ | ⟨y,hy⟩
    · exact ⟨false,y,hy⟩
    · exact ⟨true,y,hy⟩
  · intro j
    cases j
    · change IsOpenImmersion a
      infer_instance
    · change IsOpenImmersion b
      infer_instance

private theorem binaryCoverDesc {X X₀ X₁ T : Scheme.{u}}
    (a : X₀ ⟶ X) (b : X₁ ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b]
    (h : Set.range a ∪ Set.range b = Set.univ) (a' : X₀ ⟶ T) (b' : X₁ ⟶ T)
    (hm : pullback.fst a b ≫ a' = pullback.snd a b ≫ b') :
    ∃ f : X ⟶ T, a ≫ f = a' ∧ b ≫ f = b' := by
  let U := binaryOpenCover a b h
  let F : ∀ j : U.I₀, U.X j ⟶ T := by
    intro j
    cases j
    · exact a'
    · exact b'
  have hc : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ F i =
      pullback.snd (U.f i) (U.f j) ≫ F j := by
    intro i j
    cases i <;> cases j
    · change pullback.fst a a ≫ a' = pullback.snd a a ≫ a'
      exact congrArg (fun z => z ≫ a') ((cancel_mono a).mp pullback.condition)
    · exact hm
    · change pullback.fst b a ≫ b' = pullback.snd b a ≫ a'
      let k := pullbackSymmetry b a
      calc
        _ = k.hom ≫ (pullback.snd a b ≫ b') :=
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun z => z ≫ b') (pullbackSymmetry_hom_comp_snd b a))).symm
        _ = k.hom ≫ (pullback.fst a b ≫ a') :=
          congrArg (fun z => k.hom ≫ z) hm.symm
        _ = _ := (Category.assoc _ _ _).symm.trans
          (congrArg (fun z => z ≫ a') (pullbackSymmetry_hom_comp_fst b a))
    · change pullback.fst b b ≫ b' = pullback.snd b b ≫ b'
      exact congrArg (fun z => z ≫ b') ((cancel_mono b).mp pullback.condition)
  exact ⟨U.glueMorphisms F hc, U.ι_glueMorphisms F hc false, U.ι_glueMorphisms F hc true⟩

theorem binaryCoverHomExt {X X₀ X₁ T : Scheme.{u}}
    (a : X₀ ⟶ X) (b : X₁ ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b]
    (h : Set.range a ∪ Set.range b = Set.univ) (f g : X ⟶ T)
    (ha : a ≫ f = a ≫ g) (hb : b ≫ f = b ≫ g) : f = g := by
  apply (binaryOpenCover a b h).hom_ext
  intro j
  cases j
  · exact ha
  · exact hb

private theorem reverseProjection {A B L R : Scheme.{u}}
    (k : L ≅ R) (e : A ≅ B)
    (l : L ⟶ A) (r : R ⟶ B) (h : k.hom ≫ r = l ≫ e.hom) :
    k.inv ≫ l = r ≫ e.inv := by
  apply (cancel_mono e.hom).mp
  calc
    _ = k.inv ≫ (l ≫ e.hom) := Category.assoc _ _ _
    _ = k.inv ≫ k.hom ≫ r := congrArg (fun z => k.inv ≫ z) h.symm
    _ = r := k.inv_hom_id_assoc _
    _ = r ≫ 𝟙 B := (Category.comp_id r).symm
    _ = r ≫ (e.inv ≫ e.hom) :=
      congrArg (fun z : B ⟶ B => r ≫ z) e.inv_hom_id.symm
    _ = _ := (Category.assoc r e.inv e.hom).symm

private theorem overlapDescent {X X₀ X₁ Y Y₀ Y₁ : Scheme.{u}}
    (a : X₀ ⟶ X) (b : X₁ ⟶ X) (c : Y₀ ⟶ Y) (d : Y₁ ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] [IsOpenImmersion d]
    (e : X₀ ≅ Y₀) (f : X₁ ≅ Y₁) (k : pullback a b ≅ pullback c d)
    (h₀ : k.hom ≫ pullback.fst c d = pullback.fst a b ≫ e.hom)
    (h₁ : k.hom ≫ pullback.snd c d = pullback.snd a b ≫ f.hom) :
    pullback.fst a b ≫ e.hom ≫ c = pullback.snd a b ≫ f.hom ≫ d := by
  calc
    _ = (pullback.fst a b ≫ e.hom) ≫ c := (Category.assoc _ _ _).symm
    _ = (k.hom ≫ pullback.fst c d) ≫ c := congrArg (fun z => z ≫ c) h₀.symm
    _ = k.hom ≫ (pullback.fst c d ≫ c) := Category.assoc _ _ _
    _ = k.hom ≫ (pullback.snd c d ≫ d) := congrArg (fun z => k.hom ≫ z) pullback.condition
    _ = (k.hom ≫ pullback.snd c d) ≫ d := (Category.assoc _ _ _).symm
    _ = (pullback.snd a b ≫ f.hom) ≫ d := congrArg (fun z => z ≫ d) h₁
    _ = _ := Category.assoc _ _ _

private theorem binaryGlueInverse_onArm {X X₀ Y Y₀ : Scheme.{u}}
    (a : X₀ ⟶ X) (c : Y₀ ⟶ Y) (e : X₀ ≅ Y₀) (F : X ⟶ Y) (G : Y ⟶ X)
    (hF : a ≫ F = e.hom ≫ c) (hG : c ≫ G = e.inv ≫ a) :
    a ≫ (F ≫ G) = a ≫ 𝟙 X := by
  calc
    _ = (a ≫ F) ≫ G := (Category.assoc _ _ _).symm
    _ = (e.hom ≫ c) ≫ G := congrArg (fun z => z ≫ G) hF
    _ = e.hom ≫ (c ≫ G) := Category.assoc _ _ _
    _ = e.hom ≫ e.inv ≫ a := congrArg (fun z => e.hom ≫ z) hG
    _ = _ := by simp only [Iso.hom_inv_id_assoc, Category.comp_id]

theorem iso_of_binaryOpenCovers {X X₀ X₁ Y Y₀ Y₁ : Scheme.{u}}
    (a : X₀ ⟶ X) (b : X₁ ⟶ X) (c : Y₀ ⟶ Y) (d : Y₁ ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] [IsOpenImmersion d]
    (hX : Set.range a ∪ Set.range b = Set.univ)
    (hY : Set.range c ∪ Set.range d = Set.univ)
    (e : X₀ ≅ Y₀) (f : X₁ ≅ Y₁) (k : pullback a b ≅ pullback c d)
    (h₀ : k.hom ≫ pullback.fst c d = pullback.fst a b ≫ e.hom)
    (h₁ : k.hom ≫ pullback.snd c d = pullback.snd a b ≫ f.hom) :
    ∃ F : X ≅ Y, a ≫ F.hom = e.hom ≫ c ∧ b ≫ F.hom = f.hom ≫ d := by
  obtain ⟨F,hFa,hFb⟩ := binaryCoverDesc a b hX (e.hom ≫ c) (f.hom ≫ d)
    (overlapDescent a b c d e f k h₀ h₁)
  obtain ⟨G,hGc,hGd⟩ := binaryCoverDesc c d hY (e.inv ≫ a) (f.inv ≫ b)
    (overlapDescent c d a b e.symm f.symm k.symm
      (reverseProjection k e _ _ h₀) (reverseProjection k f _ _ h₁))
  have hFG : F ≫ G = 𝟙 X :=
    binaryCoverHomExt a b hX _ _ (binaryGlueInverse_onArm a c e F G hFa hGc)
      (binaryGlueInverse_onArm b d f F G hFb hGd)
  have hGF : G ≫ F = 𝟙 Y :=
    binaryCoverHomExt c d hY _ _ (binaryGlueInverse_onArm c a e.symm G F hGc hFa)
      (binaryGlueInverse_onArm d b f.symm G F hGd hFb)
  exact ⟨⟨F,G,hFG,hGF⟩,hFa,hFb⟩

end EPIPaperI.CobleSecondBlowupChart
