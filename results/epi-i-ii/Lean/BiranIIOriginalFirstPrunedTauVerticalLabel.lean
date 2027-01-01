import BiranIIOriginalFirstPrebaseTauZeroEqualsExceptional
import BiranIIOriginalGluedPrunedTauOpen

/-! The exact original label E_i and absolute parameter zero agree after
restriction to the true original localization of the τ arm. -/
namespace BiranII.OriginalFirstPrunedTauVerticalLabel
open BiranII.OriginalFirstPrebaseTauZeroEqualsExceptional
open BiranII.OriginalGluedPrunedTauOpen BiranII.OriginalNativePrunedReesRestriction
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

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal



open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseNativeTauExceptionalChart

theorem actual_original_first_pruned_tau_zero_is_own_vertical_label
    (i : ι) (d : A i) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    let jN := originalGluedPrunedTauOpen (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i hτ d
    (m₀).ker.comap jN = ((emb i).ker).comap jN := by
  intro jN
  let W := Hi i hτ
  let H := Ideal.affineBlowup (Jb i) (Polynomial.X : Polynomial (A i))
    (Localization.Away (Polynomial.X : Polynomial (A i)))
  let N := Localization.Away (algebraMap (Polynomial (A i)) H (Polynomial.C d))
  let u : CommRingCat.of W ⟶ CommRingCat.of N :=
    @CommRingCat.ofHom W N _ _ (originalNativePrunedReesRestriction (Jb i) d hτ)
  let z : Spec (CommRingCat.of W) ⟶ Zb := std i hτ
  let r : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of W) := Spec.map u
  have hread : jN = r ≫ z := rfl
  have hz : (m₀).ker.comap z = ((emb i).ker).comap z :=
    actual_original_first_prebase_tau_zero_equals_exceptional_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  rw [hread, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hz]

end
end BiranII.OriginalFirstPrunedTauVerticalLabel
