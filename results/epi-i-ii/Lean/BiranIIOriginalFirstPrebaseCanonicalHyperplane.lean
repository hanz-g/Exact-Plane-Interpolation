import BiranIIOriginalFirstPlaneCoordinateWitness

/-! The true attaching ideal on original E_i is precisely the pullback
of the target τ hyperplane ideal, obtained on the actual three chart
cover of the same label. Ballast model and support-only identity avoided. -/
namespace BiranII.OriginalFirstPrebaseCanonicalHyperplane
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))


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

open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.OriginalFirstPrebaseAttachingHyperplaneIdeal

theorem actual_original_first_prebase_attaching_canonical_hyperplane
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))))
    (eP : pullback uY (p i) ≅ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (hCanon : OriginalFirstPlaneCoordinates
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP) :
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jreal := ((U.ι ≫ m₀).ker).comap (emb i)
    let Jtarget := (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))).ker
    Jreal = Jtarget.comap eP.hom := by
  intro U Jreal Jtarget
  unfold OriginalFirstPlaneCoordinates at hCanon
  obtain ⟨b,hb,hEq⟩ := hCanon
  have H := actual_original_first_prebase_attaching_hyperplane_ideal
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEtale b hb
  exact H.trans (congrArg (Jtarget.comap ·) hEq.symm)
end
end BiranII.OriginalFirstPrebaseCanonicalHyperplane
