import BiranIIOriginalFirstPhysicalSigmaRosterGoodOpen

/-! The actual marked sections pulled back to a common good open of the
same original relative first family. The true pullback map is fixed. -/
namespace BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


local notation "zPar" => (parameterZero (k := k))

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalGoodOpenBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "S" => (physicalGoodOpenBase R)
local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))

private theorem firstPhysicalSigmaMarkIsSection (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (a : Σ i, Marks i) :
    m t r M a ≫ f t = 𝟙 S :=
  pullback.lift_snd _ _ _

private theorem firstPhysicalSigmaOpenMarkComm (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalGoodOpenBase R).Opens) (a : Σ i, Marks i) :
    𝟙 D.toScheme ≫ D.ι = (D.ι ≫ m t r M a) ≫ f t := by
  rw [Category.id_comp, Category.assoc, firstPhysicalSigmaMarkIsSection
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M a, Category.comp_id]

def originalFirstPhysicalSigmaOpenMark (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalGoodOpenBase R).Opens) (a : Σ i, Marks i) :
    D.toScheme ⟶ pullback (f t) D.ι :=
  (IsPullback.of_hasPullback (f t) D.ι).flip.lift (𝟙 D.toScheme) (D.ι ≫ m t r M a)
    (firstPhysicalSigmaOpenMarkComm (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a)

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_physical_sigma_open_mark_projections (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalGoodOpenBase R).Opens) (a : Σ i, Marks i) :
    q t r M D a ≫ pullback.fst (f t) D.ι = D.ι ≫ m t r M a ∧
    q t r M D a ≫ pullback.snd (f t) D.ι = 𝟙 D.toScheme :=
  ⟨(IsPullback.of_hasPullback (f t) D.ι).flip.lift_snd _ _ _,
   (IsPullback.of_hasPullback (f t) D.ι).flip.lift_fst _ _ _⟩

theorem actual_original_first_physical_sigma_open_mark_cartesian (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalGoodOpenBase R).Opens) (a : Σ i, Marks i) :
    IsPullback (q t r M D a) D.ι (pullback.fst (f t) D.ι) (m t r M a) := by
  have hrect : IsPullback (𝟙 D.toScheme) D.ι D.ι (m t r M a ≫ f t) := by
    rw [firstPhysicalSigmaMarkIsSection (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M a]
    exact IsPullback.of_id_fst
  exact IsPullback.of_right' hrect (IsPullback.of_hasPullback (f t) D.ι).flip

theorem actual_original_first_physical_sigma_open_mark_closed [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalGoodOpenBase R).Opens)
    (a : Σ i, Marks i) : IsClosedImmersion (q t r M D a) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (actual_original_first_physical_sigma_open_mark_cartesian (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a).flip
    (actual_original_first_physical_roster_entry_closed (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      a.1 t r (M a.1 a.2) h0).1

end
end BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
