import EPIPaperISexticOriginalCobleNormalizationCommonArms

/-! Glue the two actual common cover arms into an isomorphism of the
canonical normalization with the genuine original schematic strict transform.
The forward arrow is over the fixed original quotient sextic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

private abbrev twoPiece (A V : Scheme.{u}) : Bool → Scheme.{u}
  | false => A
  | true => V

private def twoPieceMap {A V Z : Scheme.{u}} (a : A ⟶ Z) (v : V ⟶ Z) :
    (i : Bool) → twoPiece A V i ⟶ Z
  | false => a
  | true => v

private def twoPieceCover {A V Z : Scheme.{u}} (a : A ⟶ Z) (v : V ⟶ Z)
    [IsOpenImmersion a] [IsOpenImmersion v]
    (hC : a.opensRange ⊔ v.opensRange = ⊤) : Z.OpenCover.{0} where
  I₀ := Bool
  X := twoPiece A V
  f := twoPieceMap a v
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      have hx : x ∈ a.opensRange ⊔ v.opensRange :=
        (congrArg (fun W : Z.Opens => x ∈ W) hC).mpr (Set.mem_univ x)
      change x ∈ a.opensRange ∨ x ∈ v.opensRange at hx
      rcases hx with hx | hx
      · have ha : x ∈ Set.range a := (Scheme.Hom.mem_opensRange (f := a)).mp hx
        refine ⟨false, ?_⟩
        change x ∈ Set.range a
        exact ha
      · have hv : x ∈ Set.range v := (Scheme.Hom.mem_opensRange (f := v)).mp hx
        refine ⟨true, ?_⟩
        change x ∈ Set.range v
        exact hv
    · rintro (_ | _)
      · change IsOpenImmersion a
        exact ‹IsOpenImmersion a›
      · change IsOpenImmersion v
        exact ‹IsOpenImmersion v›

private theorem maps_eq_in_common_open {T Z Q V : Scheme.{u}}
    (π : Z ⟶ Q) (v : V ⟶ Z) [IsOpenImmersion v]
    [Mono (v ≫ π)] (U : Q.Opens) (hV : v.opensRange = π ⁻¹ᵁ U)
    (f g : T ⟶ Z) (hπ : f ≫ π = g ≫ π)
    (hf : Set.range (f ≫ π) ⊆ (U : Set Q)) : f = g := by
  have hg : Set.range (g ≫ π) ⊆ (U : Set Q) :=
    (congrArg (fun a : T ⟶ Q => Set.range a ⊆ (U : Set Q)) hπ).mp hf
  have hin (a : T ⟶ Z) (ha : Set.range (a ≫ π) ⊆ (U : Set Q)) :
      Set.range a ⊆ Set.range v := by
    rintro _ ⟨x,rfl⟩
    have hx : π (a x) ∈ U := ha ⟨x, Scheme.Hom.comp_apply a π x⟩
    have hx' : a x ∈ π ⁻¹ᵁ U := (Scheme.Hom.mem_preimage π).mpr hx
    exact Scheme.Hom.mem_opensRange.mp (hV.ge hx')
  let F := IsOpenImmersion.lift v f (hin f hf)
  let G := IsOpenImmersion.lift v g (hin g hg)
  have hF : F ≫ v = f := IsOpenImmersion.lift_fac _ _ _
  have hG : G ≫ v = g := IsOpenImmersion.lift_fac _ _ _
  have he : F = G := (cancel_mono (v ≫ π)).mp <|
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ π) hF).trans
        (hπ.trans ((congrArg (fun k => k ≫ π) hG.symm).trans (Category.assoc _ _ _))))
  exact hF.symm.trans ((congrArg (fun k => k ≫ v) he).trans hG)

private theorem commonArms_compatible {A V X Y Q : Scheme.{u}}
    (a : A ⟶ X) (b : V ⟶ X) (c : A ⟶ Y) (d : V ⟶ Y)
    (π : X ⟶ Q) (ρ : Y ⟶ Q) (U : Q.Opens)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion d]
    (ha : a ≫ π = c ≫ ρ)
    (hb : b ≫ π = d ≫ ρ)
    (hD : d.opensRange = ρ ⁻¹ᵁ U)
    (hd : Set.range (d ≫ ρ) ⊆ (U : Set Q))
    [Mono (d ≫ ρ)] :
    ∀ i j, pullback.fst (twoPieceMap a b i) (twoPieceMap a b j) ≫ twoPieceMap c d i =
      pullback.snd (twoPieceMap a b i) (twoPieceMap a b j) ≫ twoPieceMap c d j := by
  have hr (i : Bool) : twoPieceMap a b i ≫ π = twoPieceMap c d i ≫ ρ := by
    cases i
    · exact ha
    · exact hb
  have hDcomp {T : Scheme.{u}} (f : T ⟶ V) :
      Set.range ((f ≫ d) ≫ ρ) ⊆ (U : Set Q) := by
    rintro _ ⟨z,rfl⟩
    apply hd
    exact ⟨f z, (Scheme.Hom.comp_apply f (d ≫ ρ) z).symm.trans
      (congrArg (fun k : T ⟶ Q => k z) (Category.assoc f d ρ).symm)⟩
  intro i j
  let x := twoPieceMap a b i
  let y := twoPieceMap a b j
  let s := twoPieceMap c d i
  let t := twoPieceMap c d j
  let l := pullback.fst x y
  let r := pullback.snd x y
  have hπ : (l ≫ s) ≫ ρ = (r ≫ t) ≫ ρ := by
    calc
      _ = l ≫ (s ≫ ρ) := Category.assoc _ _ _
      _ = l ≫ (x ≫ π) := congrArg (fun f => l ≫ f) (hr i).symm
      _ = (l ≫ x) ≫ π := (Category.assoc _ _ _).symm
      _ = (r ≫ y) ≫ π := congrArg (fun f => f ≫ π) pullback.condition
      _ = r ≫ (y ≫ π) := Category.assoc _ _ _
      _ = r ≫ (t ≫ ρ) := congrArg (fun f => r ≫ f) (hr j)
      _ = _ := (Category.assoc _ _ _).symm
  change l ≫ s = r ≫ t
  cases i <;> cases j
  · change pullback.fst a a ≫ c = pullback.snd a a ≫ c
    exact congrArg (fun f => f ≫ c) ((cancel_mono a).mp pullback.condition)
  · change pullback.fst a b ≫ c = pullback.snd a b ≫ d
    exact (maps_eq_in_common_open ρ d U hD (pullback.snd a b ≫ d)
      (pullback.fst a b ≫ c) hπ.symm (hDcomp (pullback.snd a b))).symm
  · change pullback.fst b a ≫ d = pullback.snd b a ≫ c
    exact maps_eq_in_common_open ρ d U hD (pullback.fst b a ≫ d)
      (pullback.snd b a ≫ c) hπ (hDcomp (pullback.fst b a))
  · change pullback.fst b b ≫ d = pullback.snd b b ≫ d
    exact congrArg (fun f => f ≫ d) ((cancel_mono b).mp pullback.condition)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private def originalCobleNormalizationIsoStrictTransformWithReadback :
    { e : literalOriginalAbsoluteNormalization K ≅ OriginalCobleActualStrictTransform K //
        e.hom ≫ originalCobleActualStrictTransformToCurve K =
          literalOriginalAbsoluteNormalizationToQ K } := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let h := originalCobleActualStrictTransformToCurve K
  let W := originalCobleCurvePuncturedOpen K
  let U := literalSexticQuotientY0Open K
  let p := literalOriginalNormalizationAChart K
  let q := originalCobleNormalizationRightLeg K
  let Hg := originalCobleStrictTransform_A_cartesian_exists K
  let a := Classical.choose Hg
  have ha := Classical.choose_spec Hg
  let b := originalCobleStrictTransformRightLeg K
  let _ : IsOpenImmersion p := literalOriginalNormalizationAChart_isOpenImmersion K
  let _ : IsOpenImmersion q := originalCobleNormalizationRightLeg_isOpenImmersion K
  let _ : IsOpenImmersion a := originalCobleStrictTransformLeftLeg_isOpenImmersion K a ha
  let _ : IsOpenImmersion b := originalCobleStrictTransformRightLeg_isOpenImmersion K
  have hp : p ≫ n = a ≫ h :=
    (literalOriginalNormalizationAChart_over K).trans ha.w
  have hq : q ≫ n = W.ι := originalCobleNormalizationRightLeg_over_curve K
  have hb : b ≫ h = W.ι := originalCobleStrictTransformRightLeg_over_curve K
  let _ : Mono (q ≫ n) := (congrArg (fun f => Mono f) hq).mpr inferInstance
  let _ : Mono (b ≫ h) := (congrArg (fun f => Mono f) hb).mpr inferInstance
  have hW : Set.range W.ι ⊆ (W : Set (LiteralSexticQuotientProj K)) := W.range_ι.le
  have hQR : Set.range (q ≫ n) ⊆ (W : Set (LiteralSexticQuotientProj K)) :=
    (congrArg (fun f : W.toScheme ⟶ LiteralSexticQuotientProj K =>
      Set.range f ⊆ (W : Set (LiteralSexticQuotientProj K))) hq).mpr hW
  have hBR : Set.range (b ≫ h) ⊆ (W : Set (LiteralSexticQuotientProj K)) :=
    (congrArg (fun f : W.toScheme ⟶ LiteralSexticQuotientProj K =>
      Set.range f ⊆ (W : Set (LiteralSexticQuotientProj K))) hb).mpr hW
  have hQ := originalCobleNormalizationRightLeg_range K
  have hB := originalCobleStrictTransformRightLeg_range K
  have hCover : U ⊔ W = ⊤ := originalCobleNormalization_two_target_opens_cover K
  have hN : p.opensRange ⊔ q.opensRange = ⊤ :=
    (congrArg₂ (· ⊔ ·) (originalCobleNormalizationLeftLeg_range K) hQ).trans
      (n.preimage_sup.symm.trans
        ((congrArg (fun V => n ⁻¹ᵁ V) hCover).trans n.preimage_top))
  have hG : a.opensRange ⊔ b.opensRange = ⊤ :=
    (congrArg₂ (· ⊔ ·) (originalCobleStrictTransformLeftLeg_range K a ha) hB).trans
      (h.preimage_sup.symm.trans
        ((congrArg (fun V => h ⁻¹ᵁ V) hCover).trans h.preimage_top))
  let C := twoPieceCover p q hN
  let D := twoPieceCover a b hG
  let fromN := twoPieceMap a b
  let fromG := twoPieceMap p q
  have c₁ := commonArms_compatible p q a b n h W hp (hq.trans hb.symm) hB hBR
  have c₂ := commonArms_compatible a b p q h n W hp.symm (hb.trans hq.symm) hQ hQR
  let F := C.glueMorphisms fromN c₁
  let G := D.glueMorphisms fromG c₂
  have hF (i : Bool) : C.f i ≫ F = D.f i := C.ι_glueMorphisms fromN c₁ i
  have hG' (i : Bool) : D.f i ≫ G = C.f i := D.ι_glueMorphisms fromG c₂ i
  have hFG : F ≫ G = 𝟙 _ := C.hom_ext _ _ (fun i =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ G) (hF i)).trans
        ((hG' i).trans (Category.comp_id _).symm)))
  have hGF : G ≫ F = 𝟙 _ := D.hom_ext _ _ (fun i =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ F) (hG' i)).trans
        ((hF i).trans (Category.comp_id _).symm)))
  have hOver : F ≫ h = n := C.hom_ext _ _ (fun i => by
    have hv : D.f i ≫ h = C.f i ≫ n := by
      cases i
      · exact hp.symm
      · exact hb.trans hq.symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ h) (hF i)).trans hv))
  exact ⟨⟨F,G,hFG,hGF⟩,hOver⟩

def originalCobleNormalizationIsoStrictTransform :
    literalOriginalAbsoluteNormalization K ≅ OriginalCobleActualStrictTransform K :=
  (originalCobleNormalizationIsoStrictTransformWithReadback K).val

theorem originalCobleNormalizationIsoStrictTransform_over_curve :
    (originalCobleNormalizationIsoStrictTransform K).hom ≫ originalCobleActualStrictTransformToCurve K =
      literalOriginalAbsoluteNormalizationToQ K :=
  (originalCobleNormalizationIsoStrictTransformWithReadback K).property

end EPIPaperISexticProj.E0AlgebraicSpecialization
