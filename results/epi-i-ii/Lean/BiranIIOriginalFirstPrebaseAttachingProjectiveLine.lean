import BiranIIOriginalFirstPrebaseAttachingHyperplaneIdeal
import BiranIIOriginalFirstPrebaseExceptionalProjectiveIso
import BiranIIOriginalFirstPrebaseExceptionalProjectiveOverGround

/-! The actual original R_i is the literal τ=0 projective line in the
same original E_i ≅ P². The true arrow is Cartesian, not just equality
of supports, and the exceptional isomorphism is over original Spec k. -/
namespace BiranII.OriginalFirstPrebaseAttachingProjectiveLine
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

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization


open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel BiranII.ProjectiveLabelledHyperplaneIdeal


open BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis BiranII.OriginalFirstPrebaseAttachingHyperplaneOnTau
open BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
open BiranII.FiniteIdealSheafOpenCover


open BiranII.OriginalFirstPrebaseAttachingHyperplaneIdeal
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
open BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
open BiranII.ProjectiveLabelledHyperplaneClosed

theorem actual_original_first_prebase_attaching_projective_line
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun j => F (MvPolynomial.X j)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let PLine : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule
      {a : Option (Fin 2) // a ≠ none} k)
    let g : Proj (Gri i) ⟶ PPlane :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jreal := ((U.ι ≫ m₀).ker).comap (emb i)
    let j : PLine ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    ∃ b : pullback uY (p i) ⟶ Proj (Gri i), b ≫ leg i = emb i ∧
      ∃ e : pullback uY (p i) ≅ PPlane, e.hom = b ≫ g ∧
        e.hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        ∃ eR : Jreal.subscheme ≅ PLine,
          IsPullback Jreal.subschemeι eR.hom e.hom j := by
  intro P S F x hJ hx GP PPlane PLine g U Jreal j
  obtain ⟨b, hb, e, he⟩ := actual_original_first_prebase_exceptional_projective_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEtale
  have hg : e.hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) := by
    rw [he]
    exact actual_original_first_prebase_exceptional_projective_over_ground
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer b hb
  have hI' : Jreal = j.ker.comap e.hom := by
    rw [he]
    exact actual_original_first_prebase_attaching_hyperplane_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEtale b hb
  let _ : IsClosedImmersion j :=
    projective_labelled_hyperplane_isClosedImmersion (k := k) (none : Option (Fin 2))
  have hZero : Jreal.comap Jreal.subschemeι = ⊥ := by
    apply bot_unique
    refine (Scheme.IdealSheafData.le_map_iff_comap_le (I := (⊥ : Jreal.subscheme.IdealSheafData))
      (f := Jreal.subschemeι) (J := Jreal)).mp ?_
    rw [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]
  have hComap : j.ker.comap (Jreal.subschemeι ≫ e.hom) = ⊥ := by
    rw [Scheme.IdealSheafData.comap_comp, ← hI', hZero]
  have hContain : j.ker ≤ (Jreal.subschemeι ≫ e.hom).ker := by
    let f : Jreal.subscheme ⟶ PPlane := Jreal.subschemeι ≫ e.hom
    have hf : j.ker ≤ (⊥ : Jreal.subscheme.IdealSheafData).map f :=
      (Scheme.IdealSheafData.le_map_iff_comap_le
        (I := (⊥ : Jreal.subscheme.IdealSheafData)) (f := f) (J := j.ker)).mpr hComap.le
    exact hf.trans (Scheme.IdealSheafData.map_bot f).le
  let r : Jreal.subscheme ⟶ PLine :=
    IsClosedImmersion.lift j (Jreal.subschemeι ≫ e.hom) hContain
  have hr : r ≫ j = Jreal.subschemeι ≫ e.hom := IsClosedImmersion.lift_fac _ _ _
  have hκ : j.ker.comap e.hom = Jreal.subschemeι.ker := hI'.symm.trans Jreal.ker_subschemeι.symm
  have hR : IsPullback Jreal.subschemeι r e.hom j :=
    isPullback_of_isClosedImmersion Jreal.subschemeι j r e.hom hr.symm hκ
  let _ : IsIso r := hR.isIso_snd_of_isIso
  exact ⟨b, hb, e, he, hg, asIso r, hR⟩

end
end BiranII.OriginalFirstPrebaseAttachingProjectiveLine
