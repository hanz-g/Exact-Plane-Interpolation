import BiranIIOriginalCommonPrincipalParameterZero

/-! The real first physical zero family is the base change of the absolute
first prebase fibre, with both literal projections unchanged. -/
namespace BiranII.OriginalFirstPhysicalZeroBaseChange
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

theorem actual_original_first_physical_zero_is_base_change_of_prebase_fibre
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
    ∃ a : F ⟶ pullback Pu z₀,
      IsPullback a fBase (pullback.snd Pu z₀) (Spec.map g) ∧
      a ≫ pullback.fst Pu z₀ =
        (pullback.fst pE sZero ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀
  let f₁ := pullback.fst Pu (mu t)
  let f₂ := pullback.fst pX E.ι
  let f₃ := pullback.fst pE sZero
  have h₁ : IsPullback f₁ pX Pu (mu t) := IsPullback.of_hasPullback Pu (mu t)
  have h₂ : IsPullback f₂ pE pX E.ι := IsPullback.of_hasPullback pX E.ι
  have h₃ : IsPullback f₃ fBase pE sZero := IsPullback.of_hasPullback pE sZero
  have h₀ : IsPullback sZero (Spec.map g) (E.ι ≫ mu t) z₀ :=
    actual_original_common_principal_parameter_zero_cartesian (k := k) t E
  have hb : (sZero ≫ E.ι) ≫ mu t = Spec.map g ≫ z₀ :=
    (Category.assoc _ _ _).trans h₀.w
  have outer : IsPullback ((f₃ ≫ f₂) ≫ f₁) fBase Pu (Spec.map g ≫ z₀) := by
    rw [← hb]
    exact (h₃.paste_horiz h₂).paste_horiz h₁
  have abs : IsPullback (pullback.fst Pu z₀) (pullback.snd Pu z₀) Pu z₀ :=
    IsPullback.of_hasPullback Pu z₀
  have hl : ((f₃ ≫ f₂) ≫ f₁) ≫ Pu = (fBase ≫ Spec.map g) ≫ z₀ :=
    outer.w.trans (Category.assoc _ _ _).symm
  let a : F ⟶ pullback Pu z₀ := abs.lift ((f₃ ≫ f₂) ≫ f₁) (fBase ≫ Spec.map g) hl
  have ha : a ≫ pullback.fst Pu z₀ = (f₃ ≫ f₂) ≫ f₁ := abs.lift_fst _ _ _
  have hs : a ≫ pullback.snd Pu z₀ = fBase ≫ Spec.map g := abs.lift_snd _ _ _
  have outer' : IsPullback (a ≫ pullback.fst Pu z₀) fBase Pu (Spec.map g ≫ z₀) := by
    rw [ha]
    exact outer
  exact ⟨a, outer'.of_right hs abs, ha⟩

end
end BiranII.OriginalFirstPhysicalZeroBaseChange
