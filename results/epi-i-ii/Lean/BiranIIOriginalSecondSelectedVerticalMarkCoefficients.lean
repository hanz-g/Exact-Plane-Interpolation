import BiranIIOriginalSecondOwnAffineParameterZeroChart
import BiranIIOriginalFirstPhysicalVerticalLabel

/-! The original affine chart coefficient on the vertical mark is rigid.
It is the quotient of the original affine structural map, regardless of
which witness of the original chart pullback was used. -/
namespace BiranII.OriginalSecondSelectedVerticalMarkCoefficients
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open AlgebraicGeometry.Scheme.IdealSheafData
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
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalFirstPhysicalZeroVerticalCartesian
open BiranII.OriginalFirstPhysicalVerticalLabel BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

theorem actual_original_selected_vertical_mark_has_true_parameter_coeff
    (t : R) (E : (Spec (CommRingCat.of R)).Opens) [IsAffine E.toScheme] (i : ι) :
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let JC : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
    let jC : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
    let fBase : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE fBase
    let cut : F ⟶ X' := pullback.fst pE fBase
    let pr : F ⟶ Spec K := pullback.snd pE fBase
    let z₀ := parameterZero (k := k)
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let x := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Jv : X'.IdealSheafData :=
      ((pullback.fst y (p i) ≫ pullback.fst Pu z₀).ker).comap x
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let inc : Spec B ⟶ X' := (show IsAffineOpen V.val from V.property).fromSpec
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E V
      let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
      let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
      let jB : B ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := B) (Y := B₀)
        (Ideal.Quotient.mk JB)
      let hJ : JC.map cV.hom = JB := by
        change (Ideal.span ({uE t} : Set C)).map cV.hom = _
        rw [Ideal.map_span, Set.image_singleton]
      let g : K ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := K) (Y := B₀)
        (Ideal.quotientMap JB cV.hom (Ideal.map_le_iff_le_comap.mp hJ.le))
      ∀ (vE : Jv.subscheme ⟶ F) (jV : Spec B₀ ⟶ Jv.subscheme)
        (jCut : Spec B₀ ⟶ F)
        (_hV : jV ≫ vE = jCut) (_H : IsPullback jCut (Spec.map jB) cut inc),
        jV ≫ (vE ≫ pr) = Spec.map g := by
  intro S X₀ pX X' pE C uE JC K jC fBase F cut pr z₀ y x Jv V B inc cV JB B₀ jB hJ g
    vE jV jCut hV H
  have hcl : IsClosedImmersion cut :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i).1
  let _ : IsClosedImmersion cut := hcl
  obtain ⟨jCanon, HC, hCoeff, _⟩ := actual_original_second_own_affine_parameter_zero_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E V
  have hj : jCut = jCanon := (cancel_mono cut).mp (H.w.trans HC.w.symm)
  calc
    jV ≫ (vE ≫ pr) = (jV ≫ vE) ≫ pr := (Category.assoc jV vE pr).symm
    _ = jCut ≫ pr := congrArg (fun e : Spec B₀ ⟶ F => e ≫ pr) hV
    _ = jCanon ≫ pr := congrArg (fun e : Spec B₀ ⟶ F => e ≫ pr) hj
    _ = _ := hCoeff

end
end BiranII.OriginalSecondSelectedVerticalMarkCoefficients
