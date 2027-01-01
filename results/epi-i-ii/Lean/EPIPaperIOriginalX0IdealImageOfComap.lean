import EPIPaperIOriginalX0FixedDegreeAtSites

/-! Read the equality of the given ideal sheaf on the true X₀ pullback as
the literal section-ideal equality consumed by the original jet comparison.
No affine hypothesis on the full Rees space is used. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0IdealImageOfComap

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalX0FixedDegreeAtSites

noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem appLE_same_arrow {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (W : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ W) (hg : V ≤ g ⁻¹ᵁ W) :
    f.appLE W V hf = g.appLE W V hg := by
  subst g
  rfl

private theorem sections_map_eq_comap {X Y : Scheme.{u}} (J : Y.IdealSheafData)
    (j : X ⟶ Y) [IsOpenImmersion j] (W : Y.Opens) (hW : j.opensRange = W)
    (hj : (⊤ : X.Opens) ≤ j ⁻¹ᵁ W) (F : Γ(Y, W) ≅ Γ(X, ⊤))
    (hF : F.hom = j.appLE W ⊤ hj) :
    (J.sections W).map F.hom.hom = (J.comap j).sections ⊤ := by
  let i := J.subschemeι
  let r := pullback.fst j i
  let s := pullback.snd j i
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion J.subschemeι)
  let _ : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (pullback.fst j i))
  let _ : IsOpenImmersion s := inferInstanceAs (IsOpenImmersion (pullback.snd j i))
  let Q := i ⁻¹ᵁ W
  let V := r ⁻¹ᵁ (⊤ : X.Opens)
  have hVimage : s ''ᵁ V = Q := by
    change s ''ᵁ (r ⁻¹ᵁ (⊤ : X.Opens)) = i ⁻¹ᵁ W
    rw [r.preimage_top, s.image_top_eq_opensRange]
    exact (Scheme.Hom.opensRange_pullbackSnd j i).trans
      (congrArg (fun U : Y.Opens => i ⁻¹ᵁ U) hW)
  have hV : V ≤ s ⁻¹ᵁ Q :=
    ((s.preimage_image_eq V).symm.trans
      (congrArg (fun U : J.subscheme.Opens => s ⁻¹ᵁ U) hVimage)).le
  let E : Γ(J.subscheme, Q) ≅ Γ(pullback j i, V) :=
    J.subscheme.presheaf.mapIso (eqToIso hVimage).op ≪≫ s.appIso V
  have hE : E.hom = s.appLE Q V hV := by
    change (J.subscheme.presheaf.mapIso (eqToIso hVimage).op).hom ≫ (s.appIso V).hom = _
    rw [s.appIso_hom']
    change J.subscheme.presheaf.map (eqToHom hVimage).op ≫
      s.appLE (s ''ᵁ V) V (s.preimage_image_eq V).ge = s.appLE Q V hV
    exact s.map_appLE' hV hVimage
  have hw : s ≫ i = r ≫ j :=
    (pullback.condition (f := j) (g := i)).symm
  have hs : V ≤ (s ≫ i) ⁻¹ᵁ W := hV
  have hr : V ≤ (r ≫ j) ⁻¹ᵁ W := r.preimage_mono hj
  have hLeft : i.app W ≫ E.hom = (s ≫ i).appLE W V hs :=
    (congrArg (fun a : Γ(J.subscheme, Q) ⟶ Γ(pullback j i, V) => i.app W ≫ a) hE).trans
      (Scheme.Hom.comp_appLE s i W V hs).symm
  have hRight : F.hom ≫ r.app (⊤ : X.Opens) = (r ≫ j).appLE W V hr := by
    rw [hF, Scheme.Hom.app_eq_appLE r]
    exact Scheme.Hom.appLE_comp_appLE r j W ⊤ V hj le_rfl
  have hSquare : i.app W ≫ E.hom = F.hom ≫ r.app (⊤ : X.Opens) :=
    hLeft.trans ((appLE_same_arrow hw W V hs hr).trans hRight.symm)
  have hMem (x : Γ(Y, W)) :
      x ∈ J.sections W ↔ F.hom.hom x ∈ (J.comap j).sections (⊤ : X.Opens) := by
    change x ∈ J.sections W ↔ F.hom.hom x ∈ r.ker.sections (⊤ : X.Opens)
    have hValue : E.hom.hom ((i.app W).hom x) = (r.app (⊤ : X.Opens)).hom (F.hom.hom x) :=
      congrArg (fun a : Γ(Y, W) ⟶ Γ(pullback j i, V) => a.hom x) hSquare
    have hZero : (i.app W).hom x = 0 ↔ (r.app (⊤ : X.Opens)).hom (F.hom.hom x) = 0 := by
      rw [← hValue]
      exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso E.hom).1).symm
    exact (J.mem_sections_iff (U := W) (s := x)).trans
      (hZero.trans (r.mem_ker_sections_iff (U := (⊤ : X.Opens)) (s := F.hom.hom x)).symm)
  have hComap : J.sections W = ((J.comap j).sections (⊤ : X.Opens)).comap F.hom.hom :=
    SetLike.ext hMem
  exact (congrArg (Ideal.map F.hom.hom) hComap).trans
    (Ideal.map_comap_of_surjective F.hom.hom (ConcreteCategory.bijective_of_isIso F.hom).2 _)

/-- Read the same ideal-sheaf equality back along the existing actual section
isomorphism. The hypothesis is the geometric identification, not an assumed
equality of Γ-ideals or of supports. -/
theorem original_idealImageCompatibility_of_comap
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*}
    (π : Y ⟶ originalPlane K) (p : ι → K × K)
    (e : (preimage₀ π).toScheme ≅ affineRees p) (n : ι → ℕ) (J : Y.IdealSheafData)
    (hJ : J.comap (affineIntoOriginal π p e) = EPI.MarkedCenter.sheaf n p) :
    IdealImageCompatibility π p e n J := by
  let _ : IsOpenImmersion (affineIntoOriginal π p e) := by
    change IsOpenImmersion (e.inv ≫ (preimage₀ π).ι)
    infer_instance
  have hW : (affineIntoOriginal π p e).opensRange = preimage₀ π :=
    (Scheme.Hom.opensRange_comp_of_isIso e.inv (preimage₀ π).ι).trans
      (Scheme.Opens.opensRange_ι (preimage₀ π))
  change (J.sections (preimage₀ π)).map (chartΓIso π p e).hom.hom =
    (EPI.MarkedCenter.sheaf n p).sections ⊤
  exact (sections_map_eq_comap J (affineIntoOriginal π p e) (preimage₀ π) hW
    (affineIntoOriginal_top π p e) (chartΓIso π p e) (chartΓIso_hom π p e)).trans
    (congrArg (fun I : (affineRees p).IdealSheafData => I.sections ⊤) hJ)

/-- The earlier real coefficient test, with its original over-plane square
and one genuine ideal-sheaf equality. No global support is needed here. -/
theorem same_original_closed_coefficient_zero_iff_atSites_of_comap
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*} [Fintype ι]
    (π : Y ⟶ originalPlane K) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p) (J : Y.IdealSheafData)
    (hπ : (affineIntoOriginal π p e) ≫ π = affineπ p ≫ parameterization K)
    (hJ : J.comap (affineIntoOriginal π p e) = EPI.MarkedCenter.sheaf n p)
    (hp : Function.Injective p) (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    (J.subschemeι.app (preimage₀ π)).hom
        ((π.app (originalOpen K)).hom (fixedDegreeCoefficient K D c)) = 0 ↔
      BiranII.atSites n p (D + 1) c = 0 :=
  same_original_closed_coefficient_zero_iff_atSites K π p n e J hπ
    (original_idealImageCompatibility_of_comap π p e n J hJ) hp D c

end
end EPIPaperI.OriginalX0IdealImageOfComap
