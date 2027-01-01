import BiranIIOriginalFirstPrebaseMarkedThreeOpenCover
import BiranIIOriginalFirstGluedStandardReesChart

/-! Keep the original atlas's actual typed marked cover and its
dependent marked/off tag objects separate. No proof-driven retagging
of a cover of a different scheme is permitted. -/
namespace BiranII.OriginalFirstPrebaseRefinedPieceCover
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



open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstPrebaseMarkedThreeOpenCover

local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "piece" a:arg => (originalFirstReesPiece (π := π) (A := A) (v := v)
  (hv := hv) (I := I) a)


include hI avoid in
def originalFirstPrebaseMarkedCoverAt
    (i : ι) (localCoord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (localKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => localCoord (MvPolynomial.X a))) : (Proj (grade (Jb i))).OpenCover.{0} :=
  originalFirstPrebaseMarkedThreeOpenCover (k := k) (A := A i) (Y := Y)
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
    (hI := hI) (avoid := avoid i) (hp := owns i) localCoord localKer

def fixedIdentityPieceOpenCover (T : Scheme.{u}) : T.OpenCover.{0} := by
  let e : T ⟶ T := 𝟙 T
  let _ : IsIso e := by
    change IsIso (𝟙 T)
    infer_instance
  exact Scheme.coverOfIsIso (P := @IsOpenImmersion) e

def originalFirstPrebaseFixedRefinedPieceCover
    (marked : ∀ i : ι, (Proj (grade (Jb i))).OpenCover.{0})
    (a : Tb) : (piece a).OpenCover.{0} :=
  match a with
  | ⟨Sum.inl i⟩ => marked i
  | ⟨Sum.inr V⟩ => fixedIdentityPieceOpenCover (Scheme.Opens.toScheme V.val)

end
end BiranII.OriginalFirstPrebaseRefinedPieceCover
