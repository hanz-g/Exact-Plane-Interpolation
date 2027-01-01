import BiranIINativeDncPrimitivePicReadback
import BiranIIOffSupportIdealModule
import BiranIIOriginalFirstGenericVerticalIdealUnit
import BiranIIOriginalFormalFractionParameter
import BiranIIOriginalFirstReesAwayParameterBaseChange
import BiranIIWeightedHorizontalComplement
/-! All genuine original first exceptional weights become unit on the
same true fraction fibre. This uses the actual original center support
and actual parameter, including the empty original roster. -/
namespace BiranII.NativeOriginalFormalGenericVerticalPic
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "τX" => (pullback.snd π (originalParameterProjection k))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offTag" => (FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl)
local notation "offβ" => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFiniteSurfaceCenterSupport
open BiranII.WeightedHorizontalComplement Scheme.IdealSheafData
local notation "m" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)
open BiranII.OriginalFirstGenericVerticalIdealUnit BiranII.OriginalFormalFractionParameter
open BiranII.NativeDncPrimitivePicReadback BiranII.OffSupportIdealModule
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

theorem actual_native_original_formal_generic_vertical_pic
    {T : Scheme.{u}} (f : T ⟶ Zb)
    (ground : T ⟶ Spec (CommRingCat.of (FractionRing (PowerSeries k))))
    (hParam : f ≫ Pu = ground ≫ formalFractionParameter k)
    (hCart : ∀ i, (((m i).ker).comap proj).IsEffectiveCartier) :
    ∀ i : ι, (((m i).ker).comap proj).comap f = ⊤ ∧
      LineBundleClass.pullback f (mk (hCart i).toInvertibleSheaf) = 1 := by
  classical
  have hAway : Disjoint (Set.range (f ≫ Pu)) (Set.range z₀) := by
    rw [hParam,Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    exact Set.disjoint_left.mp (actual_formal_fraction_parameter_away k)
      ⟨ground x,(Scheme.Hom.comp_apply ground (formalFractionParameter k) x).symm⟩ hx
  intro i
  have hU : (((m i).ker).comap proj).comap f = ⊤ := by
    have h := actual_original_first_vertical_ideal_unit_away_parameter
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
      (I := I) (hI := hI) (avoid := avoid) (owns := owns) f hAway {i} (fun _ => 1)
    simpa only [Finset.prod_singleton,pow_one] using h
  exact ⟨hU,actual_native_cartier_pullback_class_unit f (((m i).ker).comap proj) (hCart i)
    (actual_off_support_ideal_module_pullback_unit (((m i).ker).comap proj) f hU)⟩

end
end BiranII.NativeOriginalFormalGenericVerticalPic
