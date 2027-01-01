import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeGeneratorReadback

/-! The two exact named global W-power equations on the actual native
ambient overlap differ by the literal Rees ratio power. This is an
identity before restriction to W, where the equations themselves vanish. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalPrincipalOpen K v U t
private abbrev S (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev b (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t ≫ a K v U
private abbrev g (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :=
  originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q

theorem originalCobleDVRSecondGlobalNativePower_readback_after_spec_map
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ)
    {R : CommRingCat.{u}} (c : S K v U t ⟶ R)
    (h : (⊤ : (Spec R).Opens) ≤ (Spec.map c ≫ b K v U t) ⁻¹ᵁ (V K v U t).val) :
    (Scheme.ΓSpecIso R).hom ((Spec.map c ≫ b K v U t).appLE (V K v U t).val ⊤ h (g K v U t q)) =
      c ((algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t) t.val)^q) := by
  let d := Spec.map c
  let v₀ := (V K v U t).val
  let j := b K v U t
  let h₀ : (⊤ : (Spec (S K v U t)).Opens) ≤ j ⁻¹ᵁ v₀ :=
    originalCobleDVRSecondGlobalNativeDegreeOne_maps_into_principal_open K v U t
  let h₁ : (⊤ : (Spec R).Opens) ≤ d ⁻¹ᵁ (⊤ : (Spec (S K v U t)).Opens) := le_top
  have ht : d.appLE ⊤ ⊤ h₁ = d.appTop := d.appLE_eq_app
  have he : j.appLE v₀ ⊤ h₀ ≫ d.appTop = (d ≫ j).appLE v₀ ⊤ h :=
    (congrArg (fun e => j.appLE v₀ ⊤ h₀ ≫ e) ht.symm).trans
      (Scheme.Hom.appLE_comp_appLE d j v₀ ⊤ ⊤ h₀ h₁)
  let x := g K v U t q
  have ho := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_readback K v U t q h₀
  have hf := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality c) (j.appLE v₀ ⊤ h₀ x)
  exact (congrArg (Scheme.ΓSpecIso R).hom (ConcreteCategory.congr_hom he.symm x)).trans
    (hf.trans (congrArg c ho))

abbrev originalCobleDVRSecondGlobalAmbientNativeOverlap
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  ambientNativeOverlapArrow (I K v U) t s ≫ a K v U

theorem originalCobleDVRSecondGlobalAmbientNativeOverlap_generators_read
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (q : ℕ)
    (ht : ⊤ ≤ (originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s) ⁻¹ᵁ (V K v U t).val)
    (hs : ⊤ ≤ (originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s) ⁻¹ᵁ (V K v U s).val) :
    let J := I K v U
    let R := CommRingCat.of (reesOverlap J t s)
    let j := originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s
    let z₀ := (Scheme.ΓSpecIso R).hom (j.appLE (V K v U t).val ⊤ ht (g K v U t q))
    let z₁ := (Scheme.ΓSpecIso R).hom (j.appLE (V K v U s).val ⊤ hs (g K v U s q))
    z₁ = z₀ * (reesOverlapLeftRing J t s (reesChartRatio J t s))^q := by
  let J := I K v U
  let L := reesOverlapLeftRing J t s
  let P := cobleSecondNativeOverlapRight J t s
  let R := CommRingCat.of (reesOverlap J t s)
  let j := originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s
  let F₀ := Spec.map (CommRingCat.ofHom L)
  let F₁ := Spec.map (CommRingCat.ofHom P)
  let b₀ := b K v U t
  let b₁ := b K v U s
  have H₀ : F₀ ≫ b₀ = j :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ a K v U) (ambientNativeOverlap_left J t s))
  have H₁ : F₁ ≫ b₁ = j :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ a K v U) (ambientNativeOverlap_right J t s))
  let h₀ : (⊤ : (Spec R).Opens) ≤ (F₀ ≫ b₀) ⁻¹ᵁ (V K v U t).val :=
    (congrArg (fun f : Spec R ⟶ OriginalCobleDVRSecondGlobalRees K v =>
      (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ (V K v U t).val) H₀).mpr ht
  let h₁ : (⊤ : (Spec R).Opens) ≤ (F₁ ≫ b₁) ⁻¹ᵁ (V K v U s).val :=
    (congrArg (fun f : Spec R ⟶ OriginalCobleDVRSecondGlobalRees K v =>
      (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ (V K v U s).val) H₁).mpr hs
  let z₀ := (Scheme.ΓSpecIso R).hom (j.appLE (V K v U t).val ⊤ ht (g K v U t q))
  let z₁ := (Scheme.ΓSpecIso R).hom (j.appLE (V K v U s).val ⊤ hs (g K v U s q))
  have hc₀ : z₀ = L ((algebraMap Γ(F K v,U.val) (actualReesChart J t) t.val)^q) :=
    (congrArg (Scheme.ΓSpecIso R).hom
      (ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ H₀ _ _ h₀ ht).symm (g K v U t q))).trans
        (originalCobleDVRSecondGlobalNativePower_readback_after_spec_map K v U t q (CommRingCat.ofHom L) h₀)
  have hc₁ : z₁ = P ((algebraMap Γ(F K v,U.val) (actualReesChart J s) s.val)^q) :=
    (congrArg (Scheme.ΓSpecIso R).hom
      (ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ H₁ _ _ h₁ hs).symm (g K v U s q))).trans
        (originalCobleDVRSecondGlobalNativePower_readback_after_spec_map K v U s q (CommRingCat.ofHom P) h₁)
  exact hc₁.trans ((nativeExceptionalPower_overlap J t s q).trans
    (congrArg (fun x : reesOverlap J t s => x * L (reesChartRatio J t s)^q) hc₀.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
