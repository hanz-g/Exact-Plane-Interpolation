import BiranIIOriginalFirstPhysicalVerticalLabel

/-! On the actual own selected original affine open, the actual physical first parameter cut and original vertical closed subscheme have canonically the same open chart, preserving both projections and the given original vertical lift into F. This is the first-space side of the same B_i chart. -/
namespace BiranII.OriginalFirstPhysicalSelectedVerticalCutIso
open BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalCommonPrincipalParameterZero
open BiranII.OriginalPointedCoordinateGraph

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

theorem actual_original_own_vertical_open_identifies_with_same_first_parameter_cut
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let z₀ := parameterZero (k := k)
    let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let m₀ := pullback.fst Pu z₀
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Jv : X'.IdealSheafData := ((pullback.fst uY (p i) ≫ m₀).ker).comap c
    let fCut : F ⟶ X' := pullback.fst pE sZero
    ∀ (liftV : Jv.subscheme ⟶ F)
      (_hLift : liftV ≫ fCut = Jv.subschemeι)
      (V : X'.Opens) (_hOwnCut : fCut.ker.comap V.ι = Jv.comap V.ι),
      ∃ e : pullback V.ι Jv.subschemeι ≅ pullback V.ι fCut,
        e.hom ≫ pullback.fst V.ι fCut = pullback.fst V.ι Jv.subschemeι ∧
        e.hom ≫ pullback.snd V.ι fCut = pullback.snd V.ι Jv.subschemeι ≫ liftV := by
  intro S X₀ pX X' pE C uE J K j sZero F z₀ uY m₀ c Jv fCut liftV hLift V hOwnCut
  let _ : IsClosedImmersion fCut :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i).1
  let Wv := pullback V.ι Jv.subschemeι
  let W₀ := pullback V.ι fCut
  let fᵥ : Wv ⟶ V.toScheme := pullback.fst V.ι Jv.subschemeι
  let f₀ : W₀ ⟶ V.toScheme := pullback.fst V.ι fCut
  let e : Wv ⟶ W₀ :=
    pullback.map V.ι Jv.subschemeι V.ι fCut (𝟙 V.toScheme) liftV (𝟙 X')
      (by simp only [Category.id_comp, Category.comp_id])
      (by rw [Category.comp_id, hLift])
  have hfst : e ≫ f₀ = fᵥ := by
    change e ≫ pullback.fst V.ι fCut = pullback.fst V.ι Jv.subschemeι
    simp only [e, pullback.lift_fst, Category.comp_id]
  have hsnd : e ≫ pullback.snd V.ι fCut = pullback.snd V.ι Jv.subschemeι ≫ liftV := by
    simp only [e, pullback.lift_snd]
  have hvKer : fᵥ.ker = Jv.comap V.ι := by
    change (pullback.fst V.ι Jv.subschemeι).ker = Jv.comap V.ι
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  have h0Ker : f₀.ker = fCut.ker.comap V.ι :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion fCut V.ι
  let _ : IsClosedImmersion fᵥ :=
    inferInstanceAs (IsClosedImmersion (pullback.fst V.ι Jv.subschemeι))
  let _ : IsClosedImmersion f₀ := inferInstanceAs (IsClosedImmersion (pullback.fst V.ι fCut))
  let _ : IsIso e :=
    IsClosedImmersion.isIso_of_ker_eq fᵥ f₀ e hfst (hvKer.trans (hOwnCut.symm.trans h0Ker.symm))
  exact ⟨asIso e,hfst,hsnd⟩

end
end BiranII.OriginalFirstPhysicalSelectedVerticalCutIso
