import BiranIIOriginalFirstPrebaseStrictWeightedGroundSections
import BiranIIOriginalFirstRelativeProperEtale
import BiranIIOriginalNativeTauTensorForward

/- Identify the HOld block of the generic interpolation statement against the
   existing direct-image isomorphism, for every subset of the original labels. -/
namespace BiranII.JointGluing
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
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstRelativeProperEtale EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalFirstPrebaseStrictWeightedGroundSections
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
open LinearMap Module
local notation "zOld" => (parameterZero (k := k))
local notation "mOld" => (pullback.fst Pu zOld)
local notation "uOld" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "sOld" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "markOld" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)

theorem outer_dimensions_ground [IsSeparated π] [IsIntegral Y] [Fintype ι] [DecidableEq ι]
    (hY : IsProper π)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (nV : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let sVold : Finset ι := Finset.univ
    let Uold : (pullback Pu zOld).Opens := uOld ⁻¹ᵁ (sOld ⁻¹ᵁ Wb)
    let JstrOld : (Zb).IdealSheafData := (Uold.ι ≫ mOld).ker
    let toYOld : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let _ : JstrOld.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(JstrOld.subschemeι ≫ toYOld) ≫ π⟩
    let HOld (T : Finset ι) : ℤ :=
      let JV : (Zb).IdealSheafData := ∏ b ∈ sVold, ((markOld b).ker.comap proj) ^
        (nV b + if b ∈ T then 1 else 0)
      let N : JstrOld.subscheme.Modules := siteTensor
        ((Scheme.Modules.pullback (JstrOld.subschemeι ≫ toYOld)).obj D₀)
        ((Scheme.Modules.pullback JstrOld.subschemeι).obj JV.sheaf)
      (Module.finrank k Γ(N,⊤) : ℤ)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∀ T : Finset ι, HOld T =
      let K : Y.IdealSheafData := ∏ b ∈ (Finset.univ : Finset ι), (p b).ker ^
        (nV b + if b ∈ T then 1 else 0)
      (Module.finrank k Γ(siteTensor D₀ K.sheaf,⊤) : ℤ) := by
  intro sVold Uold JstrOld toYOld overS HOld overY T
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : (BiranII.OriginalFirstPrebaseStrictSurfaceImage.originalFirstPrebaseStrictSurfaceImageIdeal
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)).subscheme.Over (Spec (CommRingCat.of k)) := overS
  have hProper : IsProper Pu := actual_original_first_glued_to_parameter_isProper_of_etale
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hY coord hCoord
  obtain ⟨_, e, _⟩ := actual_original_first_prebase_strict_weighted_ground_sections
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hCoord
    (fun b => nV b + if b ∈ T then 1 else 0) D₀ hD₀
  exact congrArg (fun n : ℕ => (n : ℤ)) e.finrank_eq

end
end BiranII.JointGluing
