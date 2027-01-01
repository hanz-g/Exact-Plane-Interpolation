import BiranIIOriginalFirstPhysicalVerticalLabel

/-! On the actual selected branch of any original mark, the native vertical-label ideal equals the actual parameter-zero ideal after restriction to the same open of X′. -/
namespace BiranII.OriginalFirstPhysicalSelectedVerticalChart
open BiranII.OriginalFirstPhysicalZeroVerticalCartesian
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

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalCommonPrincipalParameterZero
open BiranII.OriginalPointedCoordinateGraph

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

theorem actual_original_first_physical_selected_vertical_chart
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
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let z₀ := parameterZero (k := k)
    let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let m₀ := pullback.fst Pu z₀
    let q₀ : X₀ ⟶ _ := pullback.fst Pu (mu t)
    let xE : X' ⟶ X₀ := pullback.fst pX E.ι
    let c := xE ≫ q₀
    let eAbs := pullback.fst uY (p i) ≫ m₀
    let Jv : X'.IdealSheafData := eAbs.ker.comap c
    ∀ {T : Scheme.{u}} (sel : T ⟶ X₀) [IsOpenImmersion sel]
      (V : X'.Opens)
      (_hRange : V ≤ xE ⁻¹ᵁ sel.opensRange)
      (_hBranch : m₀.ker.comap (sel ≫ q₀) = eAbs.ker.comap (sel ≫ q₀)),
      fCut.ker.comap V.ι = Jv.comap V.ι := by
  intro S X₀ pX X' pE C uE J K j sZero F fCut z₀ uY m₀ q₀ xE c eAbs Jv
    T sel hOpen V hRange hBranch
  obtain ⟨a, H, _⟩ := actual_original_first_physical_zero_vertical_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  change IsPullback fCut a c m₀ at H
  let _ : IsClosedImmersion m₀ :=
    actual_original_first_prebase_absolute_cut_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  let e := H.isoPullback
  let q := pullback.fst c m₀
  have hq : e.hom ≫ q = fCut := H.isoPullback_hom_fst
  have hk : fCut.ker = m₀.ker.comap c := (congrArg Scheme.Hom.ker hq.symm).trans
    ((Scheme.Hom.ker_comp_of_isIso e.hom q).trans
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m₀ c))
  have hRange' : Set.range (V.ι ≫ xE) ⊆ Set.range sel := by
    rintro _ ⟨z, rfl⟩
    have hz : V.ι z ∈ V := z.property
    have hr := hRange hz
    change xE (V.ι z) ∈ Set.range sel at hr
    simpa only [Scheme.Hom.comp_apply] using hr
  let l : V.toScheme ⟶ T := IsOpenImmersion.lift sel (V.ι ≫ xE) hRange'
  have hl : l ≫ sel = V.ι ≫ xE := IsOpenImmersion.lift_fac sel (V.ι ≫ xE) hRange'
  have hArrow : l ≫ (sel ≫ q₀) = V.ι ≫ c :=
    (Category.assoc l sel q₀).symm.trans
      ((congrArg (fun (b : V.toScheme ⟶ X₀) => b ≫ q₀) hl).trans
        (Category.assoc V.ι xE q₀))
  have restrictLabel (L : (originalFirstGluedRees (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)).IdealSheafData) :
      (L.comap c).comap V.ι = (L.comap (sel ≫ q₀)).comap l :=
    (Scheme.IdealSheafData.comap_comp L V.ι c).symm.trans
      ((congrArg (fun b => L.comap b) hArrow.symm).trans
        (Scheme.IdealSheafData.comap_comp L l (sel ≫ q₀)))
  change fCut.ker.comap V.ι = (eAbs.ker.comap c).comap V.ι
  exact (congrArg (fun L : X'.IdealSheafData => L.comap V.ι) hk).trans
    ((restrictLabel m₀.ker).trans
      ((congrArg (fun L : T.IdealSheafData => L.comap l) hBranch).trans
        (restrictLabel eAbs.ker).symm))

end
end BiranII.OriginalFirstPhysicalSelectedVerticalChart
