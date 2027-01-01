import BiranIIOriginalFirstTypedMarkedRelativeSection

/-! The two pullback projections identify the constructed section with the specified section on
the same Rees lift. -/
namespace BiranII.OriginalFirstTypedMarkedRelativeGraphComparison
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

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))

open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstTypedMarkedRelativeSection
open BiranII.OriginalFirstGluedMarkedChartParameter BiranII.OriginalFirstGluedRelativeSectionClosed
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


local notation "Pchart" i:arg => (Proj (grade (Jb i)))
local notation "Pcoeff" i:arg => (Spec (CommRingCat.of (Polynomial (A i))))
local notation "qchart" i:arg => (Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i)))
local notation "apar" i:arg => (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))))

open BiranII.OriginalFirstGluedGraphArrow
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_typed_marked_relative_section_eq_original_graph (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (hwhole : Spec.map (CommRingCat.ofHom g) ≫ apar i = mu t) :
    originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i (originalFirstGraphTauArrow (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg) (Spec.map (CommRingCat.ofHom g)) (mu t)
      (actual_original_first_graph_tau_arrow_projection (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg) hwhole =
      sec i g hx hJ hreg t ht hk := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let T : Scheme.{u} := Pchart i
  let B : Scheme.{u} := pullback Pu (mu t)
  let l : S ⟶ T := originalFirstGraphTauArrow (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  let b : S ⟶ Pcoeff i := Spec.map (CommRingCat.ofHom g)
  let ht₀ : l ≫ qchart i = b := actual_original_first_graph_tau_arrow_projection (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  let m : S ⟶ B := originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    i l b (mu t) ht₀ hwhole
  let m' : S ⟶ B := sec i g hx hJ hreg t ht hk
  have H : m ≫ pullback.fst Pu (mu t) = l ≫ leg i ∧
      m ≫ pullback.snd Pu (mu t) = 𝟙 S :=
    actual_original_first_typed_marked_relative_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l b (mu t) ht₀ hwhole
  have H' : m' ≫ pullback.fst Pu (mu t) = l ≫ leg i ∧
      m' ≫ pullback.snd Pu (mu t) = 𝟙 S :=
    actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk
  change m = m'
  exact pullback.hom_ext (H.1.trans H'.1.symm) (H.2.trans H'.2.symm)

end
end BiranII.OriginalFirstTypedMarkedRelativeGraphComparison
