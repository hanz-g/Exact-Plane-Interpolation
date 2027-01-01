import BiranIIOriginalFirstPrebaseExceptionalProjectiveChartSquare
import BiranIIOriginalFirstPrebaseExceptionalProjectiveChartIso
import BiranIIOriginalFirstPrebaseActualAxisChartBundle
import BiranIIOriginalFirstPrebaseActualTauChartBundle
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Actual labelled E_i is the polynomial Proj on exactly the original
three directions. This composes the original E_i map to its own Rees
Proj with the canonical homogeneous coefficient map. -/
namespace BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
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

local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseExceptionalProjectiveMap
open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartIso
open BiranII.OriginalFirstPrebaseActualAxisChartBundle
open BiranII.OriginalFirstPrebaseActualTauChartBundle
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization

theorem actual_original_first_prebase_exceptional_projective_iso
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun a => F (MvPolynomial.X a)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let g : Proj (Gri i) ⟶ Proj GP :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    ∃ b : pullback uY (p i) ⟶ Proj (Gri i), b ≫ leg i = emb i ∧
      ∃ e : pullback uY (p i) ≅ Proj GP, e.hom = b ≫ g := by
  intro P S F x hJ hx GP g
  obtain ⟨b, hb, _⟩ := actual_original_first_prebase_exceptional_projective_map
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer
  let Xc := Proj GP
  let e : pullback uY (p i) ⟶ Xc := b ≫ g
  let I₀ := Option (Fin 2)
  let cp (a : I₀) : P := MvPolynomial.X a
  let hp₁ (a : I₀) : cp a ∈ GP 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k a)
  let U : Xc.OpenCover :=
    (Proj.affineOpenCoverOfIrrelevantLESpan GP cp hp₁ (fun _ => Nat.one_pos)
      ((MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le)).openCover
  have hU (a : I₀) : IsIso (U.pullbackHom e a) := by
    let H := Hi i (hx a)
    let c : S →+* H := algebraMap S H
    let Jex : Ideal H := Ideal.map c (Jb i)
    let ψ := (Ideal.Quotient.mk Jex).comp (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hx a)
    let ℓ : Spec (CommRingCat.of (H ⧸ Jex)) ⟶ Spec (CommRingCat.of (Away GP (cp a))) :=
      Spec.map (CommRingCat.ofHom ψ)
    let j : Spec (CommRingCat.of (Away GP (cp a))) ⟶ Xc := Proj.awayι GP (cp a) (hp₁ a) Nat.one_pos
    obtain ⟨e₀, _, H₀⟩ := actual_original_first_prebase_exceptional_projective_chart_square
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer b hb a
    have HA : IsPullback ℓ e₀ j e := H₀
    have hψ : Function.Bijective ψ := by
      apply actual_original_first_prebase_exceptional_projective_chart_bijective
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer a
      cases a with
      | none =>
        exact originalFirstPrebaseActualTauChartBundle
          (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
          (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale
      | some a =>
        exact originalFirstPrebaseActualAxisChartBundle
          (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
          (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale a
    let _ : IsIso ℓ := isIso_SpecMap_iff.mpr hψ
    have hLeg : HA.flip.isoPullback.inv ≫ ℓ = pullback.snd e j :=
      HA.flip.isoPullback_inv_snd
    change IsIso (pullback.snd e j)
    rw [← hLeg]
    infer_instance
  let _ : IsIso e :=
    IsZariskiLocalAtTarget.of_openCover (P := .isomorphisms Scheme) U hU
  exact ⟨b, hb, asIso e, rfl⟩

end
end BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
