import BiranIIOriginalNativePrunedMarkOldTauComparison
import BiranIIOriginalGluedPrunedTauOpen

namespace BiranII.OriginalNativePrunedMarkGluedComparison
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
local notation "toNative" i:arg hx:arg d:arg =>
  (originalNativePrunedReesRestriction (Jb i) d hx)
open BiranII.OriginalGluedPrunedTauOpen BiranII.OriginalNativePrunedMarkOldTauComparison
open BiranII.OriginalNativePrunedMarkedLift BiranII.OriginalFirstGluedGraphArrow

/-- The exact native pruned mark gives the literal old glued marked arrow. -/
theorem actual_original_native_pruned_mark_glued_graph_comparison
    (i : ι) (g : Polynomial (A i) →+* R) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (d : A i) (hu : IsUnit (g (Polynomial.C d))) :
    Spec.map (CommRingCat.ofHom (nativePrunedMarkedLift (Jb i) g hJ hreg d hu)) ≫
      originalGluedPrunedTauOpen (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i hτ d =
    originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hτ hJ hreg := by
  let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
  let W : CommRingCat.{u} := CommRingCat.of (Hi i hτ)
  let N : CommRingCat.{u} := CommRingCat.of (Nn i d)
  let S : CommRingCat.{u} := CommRingCat.of R
  let m : N ⟶ S := CommRingCat.ofHom (nativePrunedMarkedLift (Jb i) g hJ hreg d hu)
  let res : W ⟶ N :=
    @CommRingCat.ofHom (Hi i hτ) (Nn i d) _ _ (toNative i hτ d)
  let old : W ⟶ S := CommRingCat.ofHom
    (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g hτ hJ hreg).toRingHom
  let z : Spec W ⟶ Zb := chart i hτ
  let j : Spec N ⟶ Zb := originalGluedPrunedTauOpen (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i hτ d
  let lf : Spec S ⟶ Zb := originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hτ hJ hreg
  have hr : res ≫ m = old := CommRingCat.hom_ext
    (actual_original_native_pruned_mark_old_tau_comparison (v := v i)
      (π := π) (hv := hv i) (I := I) (g := g) (hx := hτ) (hJ := hJ) (hreg := hreg) d hu)
  have hj : j = Spec.map res ≫ z := rfl
  have hf : lf = Spec.map old ≫ z :=
    actual_original_first_glued_graph_factors_physical_tau (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hτ hJ hreg
  change Spec.map m ≫ j = lf
  calc
    Spec.map m ≫ j = Spec.map m ≫ (Spec.map res ≫ z) :=
      congrArg (fun (j' : Spec N ⟶ Zb) => Spec.map m ≫ j') hj
    _ = (Spec.map m ≫ Spec.map res) ≫ z := (Category.assoc _ _ _).symm
    _ = Spec.map (res ≫ m) ≫ z :=
      congrArg (fun (arrow : Spec S ⟶ Spec W) => arrow ≫ z) (Spec.map_comp res m).symm
    _ = Spec.map old ≫ z :=
      congrArg (fun (arrow : W ⟶ S) => Spec.map arrow ≫ z) hr
    _ = lf := hf.symm

end
end BiranII.OriginalNativePrunedMarkGluedComparison
