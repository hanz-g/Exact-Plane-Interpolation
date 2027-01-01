import BiranIIOriginalGluedSelectedZeroFiberMark

/-! Each actual zero-fiber marked point lies over its own original named
surface point. Distinct outer labels imply disjoint closed-fiber images,
using the original selected affine chart exclusions. -/
namespace BiranII.OriginalSelectedZeroFiberSurfaceLabels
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Lf" => (originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "zPar" => (parameterZero (k := k))
local notation "Zzero" => (pullback Pu zPar)

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison
local notation "label" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


theorem actual_original_selected_zero_fiber_mark_to_surface_label (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (hC : RingHom.comp r (RingHom.comp g Polynomial.C) = (label i).toRingHom) :
    (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g hx hJ hreg t ht hk r h0) ≫ (pullback.fst Pu zPar ≫ (proj ≫ pullback.fst π (originalParameterProjection k))) = p i := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let F : Scheme.{u} := pullback Pu (mu t)
  let C₀ : Scheme.{u} := Zzero
  let Z : Scheme.{u} := Zb
  let X : Scheme.{u} := Xb
  let B : Scheme.{u} := Spec (CommRingCat.of (Polynomial (A i)))
  let U₀ : Scheme.{u} := Spec (CommRingCat.of (A i))
  let cr : CommRingCat.of (A i) ⟶ CommRingCat.of (Polynomial (A i)) :=
    CommRingCat.ofHom (Polynomial.C : A i →+* Polynomial (A i))
  let gr : CommRingCat.of (Polynomial (A i)) ⟶ CommRingCat.of R := CommRingCat.ofHom g
  let rr : CommRingCat.of R ⟶ CommRingCat.of k := CommRingCat.ofHom r
  let lr : CommRingCat.of (A i) ⟶ CommRingCat.of k := CommRingCat.ofHom (label i).toRingHom
  let a : K ⟶ S := Spec.map rr
  let m : S ⟶ F := sec i g hx hJ hreg t ht hk
  let b : F ⟶ Z := pullback.fst Pu (mu t)
  let x : C₀ ⟶ Z := pullback.fst Pu zPar
  let q : K ⟶ C₀ := originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g hx hJ hreg t ht hk r h0
  let l : S ⟶ Z := Lf i g hx hJ hreg
  let d : Z ⟶ X := proj
  let y : X ⟶ Y := pullback.fst π (originalParameterProjection k)
  let gS : S ⟶ B := Spec.map gr
  let j : B ⟶ X := jb i
  let cS : B ⟶ U₀ := Spec.map cr
  have Hq : q ≫ x = (a ≫ m) ≫ b := pullback.lift_fst _ _ _
  have Hm : m ≫ b = l :=
    (actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g hx hJ hreg t ht hk).1
  have Hql : q ≫ x = a ≫ l :=
    Hq.trans ((Category.assoc a m b).trans (congrArg (a ≫ ·) Hm))
  have Hld : l ≫ d = gS ≫ j :=
    actual_original_first_glued_graph_arrow_blowdown (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg
  have Hjy : j ≫ y = cS ≫ v i :=
    (actual_surface_affine_parameter_cartesian (v := v i) (π := π) (hv := hv i)).w
  have Hring : (cr ≫ gr) ≫ rr = lr := CommRingCat.hom_ext hC
  have Hlab : a ≫ (gS ≫ cS) = Spec.map lr :=
    (congrArg (a ≫ ·) (Spec.map_comp cr gr).symm).trans
      ((Spec.map_comp (cr ≫ gr) rr).symm.trans (congrArg Spec.map Hring))
  have Hlast : Spec.map lr ≫ v i = p i :=
    original_surface_affine_point_reads_label (v := v i) (p := p i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
  have Hdy : l ≫ (d ≫ y) = gS ≫ (cS ≫ v i) :=
    (Category.assoc l d y).symm.trans ((congrArg (· ≫ y) Hld).trans
      ((Category.assoc gS j y).trans (congrArg (gS ≫ ·) Hjy)))
  have Hassoc : a ≫ (gS ≫ (cS ≫ v i)) = (a ≫ (gS ≫ cS)) ≫ v i :=
    (Category.assoc a gS (cS ≫ v i)).symm.trans
      ((Category.assoc (a ≫ gS) cS (v i)).symm.trans
        (congrArg (· ≫ v i) (Category.assoc a gS cS)))
  have Hfin : a ≫ (gS ≫ (cS ≫ v i)) = p i :=
    Hassoc.trans ((congrArg (· ≫ v i) Hlab).trans Hlast)
  change q ≫ (x ≫ (d ≫ y)) = p i
  exact (Category.assoc q x (d ≫ y)).symm.trans
    ((congrArg (· ≫ (d ≫ y)) Hql).trans
      ((Category.assoc a l (d ≫ y)).trans ((congrArg (a ≫ ·) Hdy).trans Hfin)))

theorem actual_original_zero_fiber_distinct_surface_labels_disjoint (i₀ i₁ : ι) (hne : i₀ ≠ i₁)
    (q₀ q₁ : Spec (CommRingCat.of k) ⟶ Zzero)
    (h₀ : q₀ ≫ (pullback.fst Pu zPar ≫ (proj ≫ pullback.fst π (originalParameterProjection k))) = p i₀)
    (h₁ : q₁ ≫ (pullback.fst Pu zPar ≫ (proj ≫ pullback.fst π (originalParameterProjection k))) = p i₁) :
    Disjoint (Set.range q₀) (Set.range q₁) := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let C₀ : Scheme.{u} := Zzero
  let down : C₀ ⟶ Y := pullback.fst Pu zPar ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
  have ha (z : ↥K) : down (q₀ z) = p i₀ z :=
    (Scheme.Hom.comp_apply q₀ down z).symm.trans (congrArg (fun h : K ⟶ Y => h z) h₀)
  have hb (z : ↥K) : down (q₁ z) = p i₁ z :=
    (Scheme.Hom.comp_apply q₁ down z).symm.trans (congrArg (fun h : K ⟶ Y => h z) h₁)
  refine Set.disjoint_left.mpr ?_
  intro z hz₀ hz₁
  obtain ⟨z₀, hz₀⟩ := hz₀
  obtain ⟨z₁, hz₁⟩ := hz₁
  have hleft : down z ∈ Set.range (v i₀) :=
    owns i₀ ⟨z₀, (ha z₀).symm.trans (congrArg (fun w : ↥C₀ => down w) hz₀)⟩
  have hright : down z ∈ Set.range (p i₁) :=
    ⟨z₁, (hb z₁).symm.trans (congrArg (fun w : ↥C₀ => down w) hz₁)⟩
  exact Set.disjoint_left.mp (avoid i₀ i₁ (Ne.symm hne)) hleft hright

end
end BiranII.OriginalSelectedZeroFiberSurfaceLabels
