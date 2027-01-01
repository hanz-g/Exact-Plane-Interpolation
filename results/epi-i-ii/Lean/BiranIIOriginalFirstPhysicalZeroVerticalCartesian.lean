import BiranIIOriginalFirstPhysicalZeroBaseChange

/-! The vertical Cartesian square between the actual physical parameter
cut and the actual original absolute cut. This is the same F, E, k and
coefficient quotient K, not just a Cartesian square over Spec K. -/
namespace BiranII.OriginalFirstPhysicalZeroVerticalCartesian
open BiranII.OriginalFirstPhysicalZeroBaseChange
open BiranII.OriginalCommonPrincipalParameterZero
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

theorem actual_original_first_physical_zero_vertical_cartesian
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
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
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fBase : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let c : X' ⟶ (pullback Pu (mu t)) := pullback.fst pX E.ι
    let q := c ≫ pullback.fst Pu (mu t)
    ∃ a : F ⟶ pullback Pu z₀,
      IsPullback (pullback.fst pE sZero) a q (pullback.fst Pu z₀) ∧
      a ≫ pullback.snd Pu z₀ = fBase ≫ Spec.map g := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ c q
  obtain ⟨a, Ha, ha⟩ := actual_original_first_physical_zero_is_base_change_of_prebase_fibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  let fCut : F ⟶ X' := pullback.fst pE sZero
  let m₀ := pullback.fst Pu z₀
  let a₀ := pullback.snd Pu z₀
  have h₁ : IsPullback (pullback.fst Pu (mu t)) pX Pu (mu t) :=
    IsPullback.of_hasPullback Pu (mu t)
  have h₂ : IsPullback c pE pX E.ι := IsPullback.of_hasPullback pX E.ι
  have h₃ : IsPullback fCut fBase pE sZero := IsPullback.of_hasPullback pE sZero
  have h₄ : IsPullback sZero (Spec.map g) (E.ι ≫ mu t) z₀ :=
    actual_original_common_principal_parameter_zero_cartesian (k := k) t E
  have hx : IsPullback q pE Pu (E.ι ≫ mu t) := h₂.paste_horiz h₁
  have hw : IsPullback fCut (a ≫ a₀) (q ≫ Pu) z₀ := by
    rw [Ha.w, hx.w]
    exact h₃.paste_vert h₄
  have hh : fCut ≫ q = a ≫ m₀ :=
    (Category.assoc fCut c (pullback.fst Pu (mu t))).symm.trans ha.symm
  exact ⟨a, hw.of_bot hh (IsPullback.of_hasPullback Pu z₀), Ha.w⟩

end
end BiranII.OriginalFirstPhysicalZeroVerticalCartesian
