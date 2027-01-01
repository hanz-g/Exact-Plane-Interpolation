import BiranIIOriginalFirstPrebaseStrictSurfaceOnNativeAxis
import BiranIIOriginalFirstPrebaseStrictSurfaceOnTau
import BiranIIOriginalFirstPrebaseThreeChartCover
import BiranIIFirstStrictNativeReesMarkedPiece

/-! Actual strict-surface image on an original marked Proj piece is
the Proj of the Rees algebra of the actual original marked point ideal
ker ρi. All three cuts and the centre readback are supplied by the
previous independently checked original theorems on the same family. -/
namespace BiranII.OriginalFirstPrebaseStrictMarkedPiece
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
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesMarkedPiece
open BiranII.FirstStrictNativeReesProjInclusion HomogeneousLocalization

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_prebase_strict_marked_piece
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let m : Ideal (A i) := RingHom.ker (AlgHom.toRingHom (ρi i))
    let hJ : Jb i = originalFirstStrictPolynomialCentre m :=
      actual_first_center_chart_ideal_readback
        (v := v i) (π := π) (hv := hv i) (p := p) (hbase := hbase) (i := i)
        (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
    let K : (Proj (grade (Jb i))).IdealSheafData := (Ipre).comap (leg i)
    ∃ e : Proj (grade m) ≅ K.subscheme,
      e.hom ≫ K.subschemeι = originalFirstStrictReesProjInclusion m ≫
        (eqToIso (congrArg (fun J : Ideal (Polynomial (A i)) => Proj (grade J)) hJ.symm)).hom := by
  intro m hJ K
  let legi : Proj (grade (Jb i)) ⟶ Zb := leg i
  have hK : K = (Ipre).comap legi := rfl
  let F := originalFirstPrebaseCoordinateCoeff coord
  let s : Option (Fin 2) → Polynomial (A i) := fun a => F (MvPolynomial.X a)
  have hSpan : Ideal.span (Set.range s) = Jb i :=
    actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  let hs (a : Option (Fin 2)) : s a ∈ Jb i := hSpan ▸ Ideal.subset_span ⟨a,rfl⟩
  have hTau : s none = Polynomial.X := actual_original_first_prebase_coordinate_parameter coord
  let hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i :=
    actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i)
      (p := p) (hbase := hbase) (i := i) (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
  refine actual_original_first_strict_marked_piece_iso m (Jb i) hJ s hSpan hs hTau hτ K ?_ ?_
  · intro a G z hz
    change K.comap (tauι i (hs (some a))) = _
    rw [hK,← Scheme.IdealSheafData.comap_comp]
    change (Ipre).comap (std i (hs (some a))) = _
    exact actual_original_first_prebase_strict_surface_on_native_axis
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEtale a
  · let P (x : Jb i) : Prop :=
      K.comap (tauι i x.property) = ⊤
    have hPair : (⟨s none,hs none⟩ : Jb i) = ⟨Polynomial.X,hτ⟩ :=
      Subtype.ext hTau
    have hP : P ⟨Polynomial.X,hτ⟩ := by
      change K.comap (tauι i hτ) = ⊤
      rw [hK,← Scheme.IdealSheafData.comap_comp]
      change (Ipre).comap (std i hτ) = ⊤
      exact actual_original_first_prebase_strict_surface_ideal_is_unit_on_tau
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) hProper i
    exact (congrArg P hPair).mpr hP

end
end BiranII.OriginalFirstPrebaseStrictMarkedPiece
