import BiranIIOriginalFirstPrebaseNativeTauExceptionalChart
import BiranIIOriginalFirstStandardReesZeroFibre
import BiranIIOriginalFirstPrebaseExceptionalProjectiveIso
import BiranIIOriginalFirstPrebaseExceptionalProjectiveOverGround
import BiranIIOriginalFirstPrebaseStrictSurfaceImage
import EPIActualPolynomialPlaneStructure

/-! The true parameter-pivot zero chart of the first original fibre
is open and smooth of dimension two over the original field: it is the
actual open in the same labelled exceptional plane E_i. No new
coordinate quotient algebra or different marked chart is introduced. -/
namespace EPI.ActualOriginalFirstTauZeroChartSmooth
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal
open BiranII.SurjectiveKernelSquare BiranII.OriginalAbsoluteAffineTauCenter

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))



open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseNativeTauExceptionalChart
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
open BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open EPI.ActualPolynomialPlaneStructure
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_tau_zero_chart_smooth
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEta : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let hx := actual_first_center_chart_tau_mem (π := π) (p := p) (hbase := hbase)
      (i := i) (v := v i) (hv := hv i) (I := I) (hI := hI) (avoid := avoid i) (hp := owns i)
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let Jτ : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let q : H →+* H ⧸ Jτ := Ideal.Quotient.mk Jτ
    ∃ l : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ pullback Pu z₀,
      IsPullback (Spec.map (CommRingCat.ofHom q)) l (std i hx) m₀ ∧
      IsOpenImmersion l ∧ SmoothOfRelativeDimension 2 (l ≫ pullback.snd Pu z₀) := by
  intro hx H c Jτ q
  obtain ⟨l, Hl, hOpen, _hGround⟩ := actual_original_first_standard_rees_zero_chart_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  obtain ⟨κ, Hκ⟩ := actual_original_first_prebase_native_tau_exceptional_chart
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  obtain ⟨e, He, _he, hEOpen⟩ := actual_original_first_prebase_exceptional_fibre_native_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
    (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom κ)) Hκ
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hEq : l = e ≫ pullback.fst uY (p i) :=
    (cancel_mono m₀).mp (Hl.w.symm.trans
      (He.w.trans (Category.assoc e (pullback.fst uY (p i)) m₀).symm))
  have hGroundY : uY ≫ π = pullback.snd Pu z₀ :=
    (actual_original_first_prebase_surface_zero_section_cartesian π).lift_snd _ _ _
  have hEmbGround : pullback.fst uY (p i) ≫ pullback.snd Pu z₀ = pullback.snd uY (p i) := by
    calc
      _ = pullback.fst uY (p i) ≫ (uY ≫ π) :=
        congrArg (pullback.fst uY (p i) ≫ ·) hGroundY.symm
      _ = (pullback.fst uY (p i) ≫ uY) ≫ π := (Category.assoc _ _ _).symm
      _ = (pullback.snd uY (p i) ≫ p i) ≫ π :=
        congrArg (· ≫ π) (pullback.condition (f := uY) (g := p i))
      _ = _ := by rw [Category.assoc, hbase i, Category.comp_id]
  obtain ⟨b, hb, eP, heP⟩ := actual_original_first_prebase_exceptional_projective_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEta
  let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let gP : Proj GP ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (R := k) GP
  have hGP : eP.hom ≫ gP = pullback.snd uY (p i) :=
    (congrArg (fun f : pullback uY (p i) ⟶ Proj GP => f ≫ gP) heP).trans
      (actual_original_first_prebase_exceptional_projective_over_ground
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer b hb)
  let _ : SmoothOfRelativeDimension 2 gP := actual_polynomial_plane_smooth k
  let _ : SmoothOfRelativeDimension 0 eP.hom := inferInstance
  have hEk : SmoothOfRelativeDimension 2 (pullback.snd uY (p i)) :=
    hGP ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (eP.hom ≫ gP)))
  let _ : SmoothOfRelativeDimension 2 (pullback.snd uY (p i)) := hEk
  let _ : IsOpenImmersion e := hEOpen
  let _ : SmoothOfRelativeDimension 0 e := inferInstance
  have hS : SmoothOfRelativeDimension 2 (e ≫ pullback.snd uY (p i)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (e ≫ pullback.snd uY (p i)))
  have hL : l ≫ pullback.snd Pu z₀ = e ≫ pullback.snd uY (p i) := by
    rw [hEq, Category.assoc, hEmbGround]
  exact ⟨l, Hl, hOpen, hL.symm ▸ hS⟩

end
end EPI.ActualOriginalFirstTauZeroChartSmooth
