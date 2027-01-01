import BiranIIOriginalFirstPrebaseAttachingProjectiveLine
import BiranIIOriginalAttachingNativeTwistingIso

/-! Canonical comparison on the original attaching line by the already
checked Cartesian hyperplane square and the two actual graded twisting
isomorphisms. The geometric arrows and original k remain unchanged. -/
namespace BiranII.OriginalFirstPrebaseAttachingTwist
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPrebaseAttachingProjectiveLine BiranII.OriginalAttachingNativeTwistingIso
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

theorem actual_original_first_prebase_attaching_twist
    (n : ℕ)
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
          IsPullback Jreal.subschemeι eR.hom e.hom j ∧
          Nonempty ((Scheme.Modules.pullback (Jreal.subschemeι ≫ b)).obj
              (Proj.twistingSheaf (Gri i) (n : ℤ)) ≅
            (Scheme.Modules.pullback eR.hom).obj
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule
                {a : Option (Fin 2) // a ≠ none} k) (n : ℤ))) := by
  intro P S F x hJ hx GP PPlane PLine g U Jreal j
  obtain ⟨b, hb, e, he, hg, eR, H⟩ := actual_original_first_prebase_attaching_projective_line
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEtale
  refine ⟨b, hb, e, he, hg, eR, H, ?_⟩
  let a : Jreal.subscheme ⟶ Proj (Gri i) := Jreal.subschemeι ≫ b
  let l : Jreal.subscheme ⟶ PLine := eR.hom
  have hc : a ≫ g = l ≫ j :=
    (Category.assoc _ _ _).trans ((congrArg (Jreal.subschemeι ≫ ·) he.symm).trans H.w)
  let M : PPlane.Modules := Proj.twistingSheaf GP (n : ℤ)
  let N : (Proj (Gri i)).Modules := Proj.twistingSheaf (Gri i) (n : ℤ)
  let L : PLine.Modules := Proj.twistingSheaf
    (MvPolynomial.homogeneousSubmodule {u : Option (Fin 2) // u ≠ none} k) (n : ℤ)
  let eG : (Scheme.Modules.pullback g).obj M ≅ N :=
    originalNativeReesTwistingIso (algebraMap k S) (Jb i) x hx hJ n
  let eJ : (Scheme.Modules.pullback j).obj M ≅ L :=
    originalLabelledAttachingTwistingIso (k := k) n
  exact ⟨(Scheme.Modules.pullback a).mapIso eG.symm ≪≫
    (Scheme.Modules.pullbackComp a g).app M ≪≫
    (Scheme.Modules.pullbackCongr hc).app M ≪≫
    ((Scheme.Modules.pullbackComp l j).app M).symm ≪≫
    (Scheme.Modules.pullback l).mapIso eJ⟩

end
end BiranII.OriginalFirstPrebaseAttachingTwist
