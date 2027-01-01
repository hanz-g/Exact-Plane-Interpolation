import BiranIIOriginalGluedPrunedTauParameterLeg
import BiranIIOriginalFirstGluedPhysicalTauParameter

namespace BiranII.OriginalGluedPrunedTauParameterLeft
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction

local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

local notation "Hn" i:arg => (Ideal.affineBlowup (Jb i)
  (Polynomial.X : Polynomial (A i)) (Localization.Away (Polynomial.X : Polynomial (A i))))
local notation "Nn" i:arg d:arg => (Localization.Away
  (algebraMap (Polynomial (A i)) (Hn i) (Polynomial.C d)))


open BiranII.OriginalGluedPrunedTauOpen BiranII.OriginalFirstGluedRelativeGraphSection

open BiranII.OriginalGluedPrunedTauParameterLeg
open BiranII.OriginalNativePrunedTauParameter BiranII.OriginalFirstGluedPhysicalTauParameter

theorem actual_original_glued_pruned_tau_parameter_left
    (i : ι) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) (d : A i) :
    originalGluedPrunedTauToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (i := i) (hτ := hτ) (d := d) =
      Spec.map (@CommRingCat.ofHom (Polynomial k) (Nn i d) _ _
        (((algebraMap (Hn i) (Nn i d)).comp (algebraMap (Polynomial (A i)) (Hn i))).comp
          (Polynomial.mapRingHom (algebraMap k (A i))))) := by
  let X : Scheme.{u} := Zb
  let W : CommRingCat.{u} := CommRingCat.of (Hi i hτ)
  let N₀ : CommRingCat.{u} := CommRingCat.of (Nn i d)
  let P₀ : CommRingCat.{u} := CommRingCat.of (Polynomial (A i))
  let B₀ : CommRingCat.{u} := CommRingCat.of (Polynomial k)
  let a : W ⟶ N₀ := @CommRingCat.ofHom (Hi i hτ) (Nn i d) _ _
    (originalNativePrunedReesRestriction (Jb i) d hτ)
  let b : P₀ ⟶ W := @CommRingCat.ofHom (Polynomial (A i)) (Hi i hτ) _ _
    (originalNativeTauAwayCoeff (Jb i) hτ)
  let c : B₀ ⟶ P₀ := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))
  let n₀ : P₀ ⟶ N₀ := @CommRingCat.ofHom (Polynomial (A i)) (Nn i d) _ _
    ((algebraMap (Hn i) (Nn i d)).comp (algebraMap (Polynomial (A i)) (Hn i)))
  let f₀ : B₀ ⟶ N₀ := @CommRingCat.ofHom (Polynomial k) (Nn i d) _ _
    (((algebraMap (Hn i) (Nn i d)).comp (algebraMap (Polynomial (A i)) (Hn i))).comp
          (Polynomial.mapRingHom (algebraMap k (A i))))
  let chart₀ : Spec W ⟶ X := chart i hτ
  let param : X ⟶ Spec B₀ := originalGluedFirstToParameter (π := π) (A := A)
    (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hOld : chart₀ ≫ param = Spec.map b ≫ Spec.map c :=
    actual_original_first_glued_physical_tau_parameter (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid)
      (owns := owns) (i := i) (hτ := hτ)
  have hn : b ≫ a = n₀ :=
    CommRingCat.hom_ext (actual_pruned_original_tau_open_coeff (Jb i) d hτ)
  have hc : c ≫ n₀ = f₀ := rfl
  have hL : Spec.map a ≫ Spec.map b = Spec.map n₀ :=
    (Spec.map_comp b a).symm.trans (congrArg Spec.map hn)
  have hR : Spec.map n₀ ≫ Spec.map c = Spec.map f₀ :=
    (Spec.map_comp c n₀).symm.trans (congrArg Spec.map hc)
  change (Spec.map a ≫ chart₀) ≫ param = Spec.map f₀
  exact (Category.assoc (Spec.map a) chart₀ param).trans
    ((congrArg (fun f : Spec W ⟶ Spec B₀ => Spec.map a ≫ f) hOld).trans
      ((Category.assoc (Spec.map a) (Spec.map b) (Spec.map c)).symm.trans
        ((congrArg (fun f : Spec N₀ ⟶ Spec P₀ => f ≫ Spec.map c) hL).trans hR)))

end
end BiranII.OriginalGluedPrunedTauParameterLeft
