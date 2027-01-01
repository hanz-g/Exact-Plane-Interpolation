import EPIPaperICobleStandardBinaryProductLaurentMaps

/-! Exact ranges, not only open-immersion properties, of the
literal forward Laurent maps and the opposite native polynomial
chart cut. These are the genuine horizontal/vertical overlap
principal opens of the original two ruling product. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
universe u
variable (K : Type u) [CommRing K]
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

theorem standardBinaryPolynomialChartArrow_preimage_rev (i : Fin 2) :
    standardBinaryPolynomialChartArrow K i ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X i.rev)=
      PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  let f := CommRingCat.ofHom (standardBinaryDehom K i)
  let a := standardBinaryChartArrow K i
  let d := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K)
    (MvPolynomial.X i.rev : MvPolynomial (Fin 2) K)
  let r := TauCeti.MvPolynomial.awayXRatio (R := K) i i.rev
  change (Spec.map f≫a)⁻¹ᵁ d=_
  let X := Spec (CommRingCat.of K[X])
  have h₀ : (Spec.map f≫a)⁻¹ᵁ d = (Spec.map f)⁻¹ᵁ (a⁻¹ᵁ d) :=
    Scheme.Hom.comp_preimage _ _ _
  have h₁ : (Spec.map f)⁻¹ᵁ (a⁻¹ᵁ d) =
      (Spec.map f)⁻¹ᵁ PrimeSpectrum.basicOpen r :=
    congrArg ((Spec.map f)⁻¹ᵁ ·) (standardBinaryChartArrow_preimage_rev K i)
  have h₂ : (Spec.map f)⁻¹ᵁ PrimeSpectrum.basicOpen r =
      (PrimeSpectrum.basicOpen (f.hom r) : X.Opens) :=
    SpecMap_preimage_basicOpen f r
  have h₃ : (PrimeSpectrum.basicOpen (f.hom r) : X.Opens) =
      PrimeSpectrum.basicOpen (Polynomial.X : K[X]) :=
    congrArg (fun z : K[X] => (PrimeSpectrum.basicOpen z : X.Opens))
      (standardBinaryDehom_rev K i)
  exact h₀.trans (h₁.trans (h₂.trans h₃))

private abbrev locMap := CommRingCat.ofHom (algebraMap K[X] (standardBinaryLaurentRing K))
private abbrev equivMap := CommRingCat.ofHom (standardBinaryLaurentPolynomialEquiv K).toRingEquiv.toRingHom

local instance locMap_open : IsOpenImmersion (Spec.map (locMap K)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of K[X]) (Polynomial.X : K[X])
local instance equivMap_iso : IsIso (equivMap K) :=
  (ConcreteCategory.isIso_iff_bijective (equivMap K)).mpr (standardBinaryLaurentPolynomialEquiv K).bijective

private theorem toLaurent_factor :
    M (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)=
      Spec.map (equivMap K)≫Spec.map (locMap K) := by
  have hf : locMap K≫equivMap K=CommRingCat.ofHom (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (standardBinaryLaurentPolynomialEquiv_forward K)
  exact (congrArg Spec.map hf).symm.trans (Spec.map_comp (locMap K) (equivMap K))

theorem standardBinaryPolynomial_toLaurent_open :
    IsOpenImmersion (M (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)) :=
  (congrArg (fun u => IsOpenImmersion u) (toLaurent_factor K)).mpr
    (IsOpenImmersion.comp (Spec.map (equivMap K)) (Spec.map (locMap K)))

attribute [local instance] standardBinaryPolynomial_toLaurent_open

theorem standardBinaryPolynomial_toLaurent_range :
    (M (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)).opensRange=
      PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  have he : (M (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)).opensRange=
      (Spec.map (equivMap K)≫Spec.map (locMap K)).opensRange :=
    TopologicalSpace.Opens.ext (congrArg (fun a : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
      Spec (CommRingCat.of K[X]) => Set.range a) (toLaurent_factor K))
  exact he.trans
    ((Scheme.Hom.opensRange_comp_of_isIso (Spec.map (equivMap K)) (Spec.map (locMap K))).trans
      (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of K[X]) (Polynomial.X : K[X])))

theorem standardBinaryPolynomial_toLaurent_open_and_range :
    IsOpenImmersion (M (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)) ∧
      (M (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)).opensRange =
        PrimeSpectrum.basicOpen (Polynomial.X : K[X]) :=
  ⟨standardBinaryPolynomial_toLaurent_open K,standardBinaryPolynomial_toLaurent_range K⟩

local instance horizontalMap_open :
    IsOpenImmersion (M (standardBinaryProductHorizontalLaurentMap K false)) :=
  standardBinaryProductHorizontalLaurentMap_open K
local instance verticalMap_open :
    IsOpenImmersion (M (standardBinaryProductVerticalLaurentMap K false)) :=
  standardBinaryProductVerticalLaurentMap_open K

theorem standardBinaryProductHorizontalLaurentMap_range :
    (M (standardBinaryProductHorizontalLaurentMap K false)).opensRange=
      (M (Polynomial.C : K[X]→+*(K[X])[X]))⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  let l := M (Polynomial.toLaurent : K[X]→+*LaurentPolynomial K)
  let p := M (Polynomial.C : K[X]→+*(K[X])[X])
  let m := M (standardBinaryProductHorizontalLaurentMap K false)
  let _ : Algebra K[X] (LaurentPolynomial K) := (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K).toAlgebra
  let _ : IsOpenImmersion l := standardBinaryPolynomial_toLaurent_open K
  have h : IsPullback (M (Polynomial.C : LaurentPolynomial K→+*(LaurentPolynomial K)[X])) m l p :=
    standardBinaryPolynomialScalarProduct_cartesian (K[X]) (LaurentPolynomial K)
  let e := h.isoPullback
  have hm : e.hom≫pullback.snd l p=m := h.isoPullback_hom_snd
  calc
    _ = (e.hom≫pullback.snd l p).opensRange :=
      (TopologicalSpace.Opens.ext (congrArg (fun z : Spec (CommRingCat.of (LaurentPolynomial K)[X]) ⟶
        Spec (CommRingCat.of (K[X])[X]) => Set.range z) hm)).symm
    _ = (pullback.snd l p).opensRange :=
      Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.snd l p)
    _ = p⁻¹ᵁ l.opensRange := Scheme.Hom.opensRange_pullbackSnd l p
    _ = _ := congrArg (p⁻¹ᵁ ·) (standardBinaryPolynomial_toLaurent_open_and_range K).2

theorem standardBinaryProductVerticalLaurentMap_range :
    (M (standardBinaryProductVerticalLaurentMap K false)).opensRange=
      (M (Polynomial.mapRingHom (Polynomial.C : K→+*K[X])))⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  let f := CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : K→+*K[X]))
  have hX : f (Polynomial.X : K[X])=Polynomial.X := Polynomial.map_X (Polynomial.C : K→+*K[X])
  exact (standardBinaryPolynomial_toLaurent_open_and_range (K[X])).2.trans
    (((SpecMap_preimage_basicOpen f (Polynomial.X : K[X])).trans
      (congrArg PrimeSpectrum.basicOpen hX)).symm)

end EPIPaperI.CobleSecondBlowupChart
