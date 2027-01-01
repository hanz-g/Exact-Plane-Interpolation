import BiranIIOriginalFirstGluedSeparated
import BiranIIOriginalFirstGluedRelativeGraphSection

namespace BiranII.OriginalFirstGluedRelativeSectionClosed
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

open BiranII.OriginalFirstGluedSeparated BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
theorem actual_original_glued_first_to_parameter_separated [IsSeparated π] :
    IsSeparated Pu := by
  let X : Scheme.{u} := Xb
  let G : Scheme.{u} := originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let f : G ⟶ X := originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let b : X ⟶ Spec (CommRingCat.of (Polynomial k)) := pullback.snd π (originalParameterProjection k)
  let _ : IsSeparated f :=
    actual_original_first_glued_to_product_separated (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsSeparated b := IsSeparated.instSndScheme π (originalParameterProjection k)
  change IsSeparated (f ≫ b)
  infer_instance

variable [Algebra k R]
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Rel" t:arg => (originalGluedRelativeFirstFamily (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t)
local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_glued_relative_graph_closed [IsSeparated π]
    (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ r : k, g (Polynomial.C (algebraMap k (A i) r)) = algebraMap k R r) :
    IsClosedImmersion (sec i g hx hJ hreg t ht hk) := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let B : Scheme.{u} := Rel t
  let f : S ⟶ B := sec i g hx hJ hreg t ht hk
  let b : B ⟶ S := pullback.snd Pu (mu t)
  let _ : IsSeparated Pu :=
    actual_original_glued_first_to_parameter_separated (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsSeparated b := IsSeparated.instSndScheme Pu (mu t)
  have h : f ≫ b = 𝟙 S :=
    (actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g hx hJ hreg t ht hk).2
  let _ : IsClosedImmersion (f ≫ b) := by
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp f b

end
end BiranII.OriginalFirstGluedRelativeSectionClosed
