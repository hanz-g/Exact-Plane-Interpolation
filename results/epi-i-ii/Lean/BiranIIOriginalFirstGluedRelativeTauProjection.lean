import BiranIIOriginalFirstGluedRelativeGraphSection
import BiranIIOriginalFirstGluedPhysicalTauChart

/-! The actual fixed first relative section projects through the true
physical tau chart. Its restriction along any supplied residue arrow uses
the same ring-map composition, before imposing the zero parameter. -/
namespace BiranII.OriginalFirstGluedRelativeTauProjection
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

open BiranII.OriginalFirstGluedGraphArrow
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedPhysicalTauChart
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Lf" => (originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Hτ" i:arg hx:arg => (HomogeneousLocalization.Away (grade (Jb i)) (monomialDegreeOne hx))

theorem actual_original_relative_graph_projection_through_tau (i : ι) (g : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ r : k, g (Polynomial.C (algebraMap k (A i) r)) = algebraMap k R r) :
    let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
    sec i g hx hJ hreg t ht hk ≫ pullback.fst Pu (mu t) =
      Spec.map (CommRingCat.ofHom (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg).toRingHom) ≫ chart i hx := by
  let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
  have h : sec i g hx hJ hreg t ht hk ≫ pullback.fst Pu (mu t) = Lf i g hx hJ hreg :=
    (actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g hx hJ hreg t ht hk).1
  exact h.trans (actual_original_first_glued_graph_factors_physical_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg)

theorem actual_original_relative_graph_point_projection_through_tau (i : ι) (g : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ r : k, g (Polynomial.C (algebraMap k (A i) r)) = algebraMap k R r)
    (r : R →+* k) :
    let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
    (Spec.map (CommRingCat.ofHom r) ≫ sec i g hx hJ hreg t ht hk) ≫ pullback.fst Pu (mu t) =
      Spec.map (CommRingCat.ofHom (r.comp (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg).toRingHom)) ≫ chart i hx := by
  let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
  let e : Hτ i hx →ₐ[Polynomial (A i)] R := originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  let er : CommRingCat.of (Hτ i hx) ⟶ CommRingCat.of R := CommRingCat.ofHom e.toRingHom
  let rr : CommRingCat.of R ⟶ CommRingCat.of k := CommRingCat.ofHom r
  let rmap : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) := Spec.map rr
  let ek : Hτ i hx →+* k := r.comp e.toRingHom
  let a : Spec (CommRingCat.of (Hτ i hx)) ⟶ Zb := chart i hx
  let s : Spec (CommRingCat.of R) ⟶ pullback Pu (mu t) := sec i g hx hJ hreg t ht hk
  let pr : pullback Pu (mu t) ⟶ Zb := pullback.fst Pu (mu t)
  have he : CommRingCat.ofHom ek = er ≫ rr := CommRingCat.ofHom_comp _ _
  have hs : s ≫ pr = Spec.map er ≫ a :=
    actual_original_relative_graph_projection_through_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk
  have hcomp : rmap ≫ Spec.map er = Spec.map (CommRingCat.ofHom ek) :=
    (Spec.map_comp er rr).symm.trans (congrArg Spec.map he.symm)
  change (rmap ≫ s) ≫ pr = Spec.map (CommRingCat.ofHom ek) ≫ a
  exact (Category.assoc rmap s pr).trans
    ((congrArg (rmap ≫ ·) hs).trans
      ((Category.assoc rmap (Spec.map er) a).symm.trans (congrArg (· ≫ a) hcomp)))

end
end BiranII.OriginalFirstGluedRelativeTauProjection
