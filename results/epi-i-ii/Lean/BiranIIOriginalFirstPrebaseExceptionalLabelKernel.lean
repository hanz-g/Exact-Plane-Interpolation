import BiranIIOriginalFirstPrebaseExceptionalFibre

/-! The genuine labelled exceptional plane defines the same kernel as
the pullback of the same original absolute marked centre. -/
namespace BiranII.OriginalFirstPrebaseExceptionalLabelKernel
open BiranII.OriginalFirstPrebaseExceptionalFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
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

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


theorem actual_original_first_prebase_exceptional_label_kernel (i : ι) :
    (pullback.fst uY (p i) ≫ m₀).ker = (mark i).ker.comap proj := by
  let e := pullback.fst uY (p i) ≫ m₀
  let a := pullback.snd uY (p i)
  let M := mark i
  let b := pullback.fst π (originalParameterProjection k) ≫ π
  let z := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))
  have hm : M ≫ pullback.fst π (originalParameterProjection k) = p i :=
    pullback.lift_fst (p i) z ((hbase i).trans (original_zero_parameter_over_base k).symm)
  have hmb : M ≫ b = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc M (pullback.fst π (originalParameterProjection k)) π).symm.trans
      ((congrArg (· ≫ π) hm).trans (hbase i))
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : IsClosedImmersion M := isClosedImmersion_of_comp_eq_id b M hmb
  have H : IsPullback e a proj M :=
    actual_original_first_prebase_exceptional_fibre_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  let ei := H.isoPullback
  let f := pullback.fst proj M
  have hread : ei.hom ≫ f = e := H.isoPullback_hom_fst
  change e.ker = M.ker.comap proj
  exact (congrArg Scheme.Hom.ker hread.symm).trans
    ((Scheme.Hom.ker_comp_of_isIso ei.hom f).trans
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion M proj))

end
end BiranII.OriginalFirstPrebaseExceptionalLabelKernel
