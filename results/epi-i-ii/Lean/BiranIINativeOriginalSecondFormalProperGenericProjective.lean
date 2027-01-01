import BiranIIOriginalSecondFormalProjective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
import BiranIIOriginalPrincipalRatioGraph
import BiranIIOriginalFirstCenterRelativeGlued

/-! The exact original selected formal second family is proper and
its actual generic scalar extensions are projective. Reuse the
native A formal projectivity theorem on the same G, selected affine
E, actual marked graph ideals with translated quadratic axes, and
the same formal lift l. No new blowup comparison or generic marking
construction. -/
namespace BiranII.NativeOriginalSecondFormalProperGenericProjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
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

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondRelativeReesBlowup
open EPI.ActualNativeMarkedReesOfficialBlowupIso


open BiranII.OriginalFirstRelativeProjective
open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalSecondRelativeReesOfficialBlowup
open BiranII.OriginalSecondRelativeReesProper
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondFormalProjective

theorem actual_native_original_second_formal_proper_generic_projective
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hY : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Y.IsProjectiveOver k)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (dir : (Σ i, Marks i) → Fin 2 → k) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
        let G : GluedSecondRees D := originalSecondRelativeReesBlowup
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
        let J : X'.IdealSheafData := Jcenter t r M E
        let C : CommRingCat.{u} := Γ(E.toScheme,⊤)
        let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
        ∀ (_graphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* Γ(X',(V a).val),
            J.ideal (V a) = (RingHom.ker (MvPolynomial.eval
              (fun j => uE (algebraMap k R (dir a j))))).map φ ∧ φ.Etale),
          let pG := G.toFirst ≫ pE
          let X := pullback pG l
          let pA := pullback.snd pG l
          let _ : X.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨pA⟩
          X.IsProjectiveOver (PowerSeries k) ∧ IsProper pA ∧
            ∀ (F : Type u) [Field F] [Algebra (PowerSeries k) F],
              let aF := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) F))
              let XF := pullback pA aF
              let pF := pullback.snd pA aF
              let _ : XF.Over (Spec (CommRingCat.of F)) := ⟨pF⟩
              XF.IsProjectiveOver F := by
  intro S X₀ pX X' pE V U W D qE hOwn hOther G J C uE hGraphs pG X pA overA
  let _ : X.Over (Spec (CommRingCat.of (PowerSeries k))) := overA
  have hProjective : X.IsProjectiveOver (PowerSeries k) :=
    actual_original_second_formal_isProjectiveOver
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) hY coord hCoord t r M h0 E l
      V hOwn hOther (fun a j => uE (algebraMap k R (dir a j))) hGraphs
  let _ : X.IsProjectiveOver (PowerSeries k) := hProjective
  refine ⟨hProjective,inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of (PowerSeries k)))),?_⟩
  intro F _ _ aF XF pF overF
  let _ : XF.Over (Spec (CommRingCat.of F)) := overF
  apply Scheme.IsProjectiveOver.of_isPullback
    (R := PowerSeries k) (S := F) (X := X) (Y := XF)
    (π := pullback.fst pA aF)
  change IsPullback (pullback.fst pA aF) (pullback.snd pA aF) pA aF
  exact IsPullback.of_hasPullback pA aF

end
end BiranII.NativeOriginalSecondFormalProperGenericProjective
