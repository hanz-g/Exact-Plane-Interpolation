import BiranIIOriginalSecondRelativeReesBlowup
import BiranIINativeFlatPulledGraphOffNonempty
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! The actual chosen original second-center has a nonempty complement
after the genuine fraction-field base change to the chosen first
family. Uses the real original mark as a point of its selected affine,
and its certified étale graph pivot as nonzero. No hidden independent
point or new center. Empty actual roster has the entire complement. -/
namespace BiranII.OriginalSecondFormalGenericOff
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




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

open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledGraphOffNonempty
local notation "L" => (FractionRing (PowerSeries k))
theorem actual_original_second_formal_generic_off_nonempty
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens)
    (g : Spec (CommRingCat.of L) ⟶ E.toScheme) [Flat g] [IsAffineHom g] :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE g
    let f := pullback.fst pE g
    let J : X'.IdealSheafData := Jcenter t r M E
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      (∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val) →
      ∀ (axis : (Σ i, Marks i) → Fin 2 → Γ(E.toScheme,⊤))
        (_graphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
          J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Etale),
      IsIntegral T → ((J.comap f).support.compl : Set ↥T).Nonempty := by
  classical
  intro X₀ pX X' pE T f J qE V hOwn axis hGraphs hInt
  let _ : IsIntegral T := hInt
  let _ : Flat f := inferInstanceAs (Flat (pullback.fst pE g))
  let _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback pE g).flip
      (inferInstance : IsAffineHom g)
  by_cases hne : Nonempty (Σ i, Marks i)
  · let a : Σ i, Marks i := Classical.choice hne
    have hq : qE a ≫ pE = 𝟙 E.toScheme :=
      (actual_original_first_physical_sigma_open_mark_projections
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
        (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E a).2
    let s : Spec (CommRingCat.of L) ⟶ T :=
      pullback.lift (g ≫ qE a) (𝟙 _) (by rw [Category.assoc,hq,Category.comp_id,Category.id_comp])
    have hs : s ≫ f = g ≫ qE a := pullback.lift_fst _ _ _
    let Q := nativeFlatPulledAffineChart f (V a)
    have hV : (Q.V.val : Set ↥T).Nonempty := by
      let y : ↥(Spec (CommRingCat.of L)) := (⊥ : PrimeSpectrum L)
      refine ⟨s y,?_⟩
      rw [Q.preimage_eq]
      apply (Scheme.Hom.mem_preimage f).mpr
      have hh : g y ∈ (qE a) ⁻¹ᵁ (V a).val := hOwn a (by trivial)
      have hmem := (Scheme.Hom.mem_preimage (qE a)).mp hh
      have hEval : f (s y) = qE a (g y) :=
        (Scheme.Hom.comp_apply s f y).symm.trans
          ((congrArg (fun (u : Spec (CommRingCat.of L) ⟶ X') => u y) hs).trans
            (Scheme.Hom.comp_apply g (qE a) y))
      change f (s y) ∈ (V a).val
      rw [hEval]
      exact hmem
    obtain ⟨φ,hJ,hEt⟩ := hGraphs a
    have hφ : φ.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hEt).1
    exact actual_native_flat_pulled_graph_off_nonempty f J (V a) Q hV
      Γ(E.toScheme,⊤) (axis a) φ hφ hJ
  · let _ : IsEmpty (Σ i, Marks i) := not_nonempty_iff.mp hne
    have htop : J = ⊤ := by
      change (⨅ a, (qE a).ker) = ⊤
      exact top_unique (le_iInf fun a => isEmptyElim a)
    rw [htop,Scheme.IdealSheafData.comap_top,Scheme.IdealSheafData.support_top]
    refine ⟨Classical.choice (inferInstance : Nonempty T),?_⟩
    change Classical.choice (inferInstance : Nonempty T) ∉ (∅ : Set ↥T)
    simp
end
end BiranII.OriginalSecondFormalGenericOff
