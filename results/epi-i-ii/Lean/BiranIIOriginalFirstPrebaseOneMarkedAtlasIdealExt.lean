import BiranIIOriginalFirstPrebaseRefinedPieceCover
import BiranIIFiniteIdealSheafOpenCover

/-! Agreement on the three native quotient comparisons for a single
original mark yields agreement of both ideals on its actual marked Rees piece. -/
namespace BiranII.OriginalFirstPrebaseOneMarkedAtlasIdealExt
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open reesAlgebra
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

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstPrebaseRefinedPieceCover

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "piece" a:arg => (originalFirstReesPiece (π := π) (A := A) (v := v)
  (hv := hv) (I := I) a)

open BiranII.FiniteIdealSheafOpenCover



open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstPrebaseMarkedThreeOpenCover BiranII.OriginalFirstPrebaseThreeChartCover

theorem actual_original_first_prebase_one_marked_atlas_ideal_ext
    (K L : (Zb).IdealSheafData) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    let F := originalFirstPrebaseCoordinateCoeff coord
    let s : Option (Fin 2) → Polynomial (A i) := fun j => F (MvPolynomial.X j)
    let hS : Ideal.span (Set.range s) = Jb i := actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hs (j : Option (Fin 2)) : s j ∈ Jb i := hS ▸ Ideal.subset_span ⟨j, rfl⟩
    (∀ j : Option (Fin 2), K.comap (std i (hs j)) = L.comap (std i (hs j))) →
      K.comap (leg i) = L.comap (leg i) := by
  intro F s hS hs h
  let C : (Proj (Gri i)).OpenCover.{0} := originalFirstPrebaseMarkedThreeOpenCover
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
    (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  apply idealSheaf_ext_of_openCover_comap C
  intro j
  let a : Option (Fin 2) := j
  let f : Spec (CommRingCat.of (Hi i (hs a))) ⟶ Proj (Gri i) := tauι i (hs a)
  let β : Proj (Gri i) ⟶ Zb := leg i
  change (K.comap β).comap f = (L.comap β).comap f
  have h₁ : K.comap (f ≫ β) = (K.comap β).comap f := Scheme.IdealSheafData.comap_comp K f β
  have h₂ : L.comap (f ≫ β) = (L.comap β).comap f := Scheme.IdealSheafData.comap_comp L f β
  have h₀ : K.comap (f ≫ β) = L.comap (f ≫ β) := h a
  exact h₁.symm.trans (h₀.trans h₂)

end
end BiranII.OriginalFirstPrebaseOneMarkedAtlasIdealExt
