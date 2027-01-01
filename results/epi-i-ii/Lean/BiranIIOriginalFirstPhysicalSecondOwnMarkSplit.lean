import BiranIIOriginalFirstPhysicalSecondOwnMarkKernel

namespace BiranII.OriginalFirstPhysicalSecondOwnMarkSplit
open BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)



open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Z" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))


open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel

/-- The actual coefficient arrow of V→B(t,D)→D, read on the same affine top ring. -/
def originalSecondOwnAffineBaseCoeff
    (t : R) (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme]
    (V : (Z t D).affineOpens) :
    Γ(D.toScheme, ⊤) ⟶ Γ(Z t D, V.val) := by
  let X : Scheme.{u} := Z t D
  let S₀ : Scheme.{u} := D.toScheme
  let C : CommRingCat.{u} := Γ(X, V.val)
  let G : CommRingCat.{u} := Γ(S₀, ⊤)
  let j : Spec C ⟶ X := V.property.fromSpec
  let p₁ : X ⟶ S₀ := pullback.snd (f t) D.ι
  let e : S₀ ≅ Spec G := S₀.isoSpec
  exact Spec.preimage (j ≫ p₁ ≫ e.hom)

theorem actual_second_own_affine_mark_eval_split
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme]
    (V : (Z t D).affineOpens) (a : Σ i, Marks i)
    (hwhole : (⊤ : D.toScheme.Opens) ≤ (q t r M D a) ⁻¹ᵁ V.val) :
    originalSecondOwnAffineBaseCoeff (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t D V ≫
      (q t r M D a).appLE V.val ⊤ hwhole = 𝟙 (Γ(D.toScheme, ⊤)) := by
  let X : Scheme.{u} := Z t D
  let U : Scheme.{u} := D.toScheme
  let C : CommRingCat.{u} := Γ(X, V.val)
  let G : CommRingCat.{u} := Γ(U, ⊤)
  let j : Spec C ⟶ X := V.property.fromSpec
  let p₁ : X ⟶ U := pullback.snd (f t) D.ι
  let e : U ≅ Spec G := U.isoSpec
  let mark : U ⟶ X := q t r M D a
  let g : C ⟶ G := mark.appLE V.val ⊤ hwhole
  let c : G ⟶ C := originalSecondOwnAffineBaseCoeff (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t D V
  change c ≫ g = 𝟙 G
  have hc : Spec.map c = j ≫ p₁ ≫ e.hom := Spec.map_preimage _
  have hg : Spec.map g ≫ j = e.inv ≫ mark :=
    actual_second_affine_own_mark_spec_readback (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D V a hwhole
  have hs : mark ≫ p₁ = 𝟙 U :=
    (actual_original_first_physical_sigma_open_mark_projections (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a).2
  have hTail : mark ≫ p₁ ≫ e.hom = e.hom :=
    (Category.assoc mark p₁ e.hom).symm.trans
      ((congrArg (fun h : U ⟶ U => h ≫ e.hom) hs).trans (Category.id_comp _))
  have hSpec : Spec.map g ≫ Spec.map c = 𝟙 (Spec G) := by
    calc
      _ = Spec.map g ≫ j ≫ p₁ ≫ e.hom := congrArg (Spec.map g ≫ ·) hc
      _ = (Spec.map g ≫ j) ≫ (p₁ ≫ e.hom) := (Category.assoc _ _ _).symm
      _ = (e.inv ≫ mark) ≫ (p₁ ≫ e.hom) := congrArg (· ≫ (p₁ ≫ e.hom)) hg
      _ = e.inv ≫ mark ≫ p₁ ≫ e.hom := Category.assoc _ _ _
      _ = e.inv ≫ e.hom := congrArg (e.inv ≫ ·) hTail
      _ = _ := e.inv_hom_id
  exact Spec.map_injective ((Spec.map_comp c g).trans (hSpec.trans (Spec.map_id G).symm))

theorem actual_second_own_affine_mark_eval_surjective
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme]
    (V : (Z t D).affineOpens) (a : Σ i, Marks i)
    (hwhole : (⊤ : D.toScheme.Opens) ≤ (q t r M D a) ⁻¹ᵁ V.val) :
    Function.Surjective (((q t r M D a).appLE V.val ⊤ hwhole).hom) := by
  let c := originalSecondOwnAffineBaseCoeff (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t D V
  let g := (q t r M D a).appLE V.val ⊤ hwhole
  have hp : c ≫ g = 𝟙 (Γ(D.toScheme, ⊤)) :=
    actual_second_own_affine_mark_eval_split (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D V a hwhole
  have hs : g.hom.comp c.hom = RingHom.id Γ(D.toScheme, ⊤) :=
    (CommRingCat.hom_comp c g).symm.trans
      ((congrArg CommRingCat.Hom.hom hp).trans CommRingCat.hom_id)
  intro x
  exact ⟨c.hom x, RingHom.congr_fun hs x⟩

end
end BiranII.OriginalFirstPhysicalSecondOwnMarkSplit
