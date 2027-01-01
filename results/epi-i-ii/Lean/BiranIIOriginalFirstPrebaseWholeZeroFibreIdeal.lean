import BiranIIOriginalFirstPrebaseFiniteUnionOnNativeChart
import BiranIIOriginalFirstPrebaseCoarseAtlasIdealExt
import BiranIIOriginalFirstPrebaseOneMarkedAtlasIdealExt
import BiranIIOriginalFirstPrebaseZeroFibreAxesUnion
import BiranIIOriginalFirstPrebaseStrictSurfaceOnTau
import BiranIIOriginalFirstPrebaseTauZeroEqualsExceptional

/-! Global scheme-theoretic union of the actual original first zero
fibre. This conclusion is about ideals; it does not assert component
irreducibility, global smoothness, or projective-line identification. -/
namespace BiranII.OriginalFirstPrebaseWholeZeroFibreIdeal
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))


local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalSupport
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram



open BiranII.OriginalFirstPrebaseExceptionalOtherUnit BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPrebaseStrictSurfaceOnOffChart
open BiranII.FiniteIdealSheafOpenCover

local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "finiteI" => (strictI ⊓ ⨅ j : ι, Scheme.Hom.ker (emb j))

open BiranII.OriginalFirstPrebaseFiniteUnionOnNativeChart
open BiranII.OriginalFirstPrebaseCoarseAtlasIdealExt
open BiranII.OriginalFirstPrebaseOneMarkedAtlasIdealExt
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstPrebaseZeroFibreAxesUnion
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseTauZeroEqualsExceptional

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

private theorem actual_tau_pair_of_exact_parameter
    (hProper : IsProper Pu) (i : ι)
    (b : Polynomial (A i)) (hb : b = Polynomial.X) (hx : b ∈ Jb i) :
    (m₀).ker.comap (std i hx) =
      (strictI).comap (std i hx) ⊓ ((emb i).ker).comap (std i hx) := by
  subst b
  have hS : (strictI).comap (std i hx) = ⊤ :=
    actual_original_first_prebase_strict_surface_ideal_is_unit_on_tau (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i
  rw [hS, top_inf_eq]
  exact actual_original_first_prebase_tau_zero_equals_exceptional_ideal (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i

theorem actual_original_first_prebase_whole_zero_fibre_ideal
    (hProper : IsProper Pu)
    (hCoordinates : ∀ i : ι, ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A i,
      (RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) ∧
      Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    (m₀).ker = finiteI := by
  refine actual_original_first_prebase_coarse_atlas_ideal_ext
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (m₀).ker finiteI ?_ ?_
  · intro i
    obtain ⟨coord, hKer, hEtale⟩ := hCoordinates i
    refine actual_original_first_prebase_one_marked_atlas_ideal_ext
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) (m₀).ker finiteI i coord hKer ?_
    intro j
    let F := originalFirstPrebaseCoordinateCoeff coord
    let s : Option (Fin 2) → Polynomial (A i) := fun z => F (MvPolynomial.X z)
    have hS : Ideal.span (Set.range s) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hX (z : Option (Fin 2)) : s z ∈ Jb i := hS ▸ Ideal.subset_span ⟨z, rfl⟩
    change (m₀).ker.comap (std i (hX j)) = (finiteI).comap (std i (hX j))
    refine actual_original_first_prebase_finite_union_on_own_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i (hX j) ?_
    cases j with
    | none =>
        exact actual_tau_pair_of_exact_parameter
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) hProper i (s none)
          (actual_original_first_prebase_coordinate_parameter coord) (hX none)
    | some pivot =>
        exact actual_original_first_prebase_zero_fibre_axes_union
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns)
          hProper i coord hKer hEtale pivot
  · intro V hV
    exact actual_original_first_prebase_finite_union_on_off_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper V hV

end
end BiranII.OriginalFirstPrebaseWholeZeroFibreIdeal
