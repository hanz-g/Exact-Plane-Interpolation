import BiranIIOriginalFirstPhysicalSecondOwnMarkKernel
import BiranIIOriginalTauSelectedAffineCenter

namespace BiranII.OriginalFirstPhysicalSecondOwnGraphIdeal
open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
open BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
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

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


local notation "zPar" => (parameterZero (k := k))

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Z" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))

local notation "J2" => (originalFirstPhysicalSecondAffineIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

/-- The graph evaluation bundled in the genuine target ring object. -/
def secondOwnGraphEvaluation (C : CommRingCat.{u}) (axis : Fin 2 → C) :
    CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
  ConcreteCategory.ofHom (C := CommRingCat) (MvPolynomial.eval axis)

/-- The exact affine center is the extension of the marked graph ideal, for the
genuine top ring of the base and the genuine affine chart V. Hgraph is the
selected scheme pullback, not just a commuting square. -/
theorem actual_second_affine_own_selected_graph_ideal
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens) (a : Σ i, Marks i)
    (hmiss : ∀ b : Σ i, Marks i, b ≠ a →
      Disjoint (V.val : Set ↥(Z t D)) (Set.range (q t r M D b)))
    (hwhole : (⊤ : D.toScheme.Opens) ≤ (q t r M D a) ⁻¹ᵁ V.val)
    (axis : Fin 2 → Γ(D.toScheme, ⊤))
    (φ : MvPolynomial (Fin 2) (Γ(D.toScheme, ⊤)) →+* Γ(Z t D, V.val))
    (Hgraph : IsPullback (Spec.map ((q t r M D a).appLE V.val ⊤ hwhole))
      (Spec.map (𝟙 (Γ(D.toScheme, ⊤))))
      (Spec.map (CommRingCat.ofHom φ)) (Spec.map (secondOwnGraphEvaluation (Γ(D.toScheme, ⊤)) axis))) :
    J2 t r M D V = (RingHom.ker (secondOwnGraphEvaluation (Γ(D.toScheme, ⊤)) axis).hom).map φ := by
  let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
  let evalAx : MvPolynomial (Fin 2) C →+* C := (secondOwnGraphEvaluation C axis).hom
  have hsurj : Function.Surjective evalAx := by
    intro x
    refine ⟨MvPolynomial.C x, ?_⟩
    change MvPolynomial.eval axis (MvPolynomial.C x) = x
    exact MvPolynomial.eval_C x
  have hs := BiranII.OriginalTauSelectedAffineCenter.map_mark_kernel_of_affine_scheme_pullback
    φ evalAx (((q t r M D a).appLE V.val ⊤ hwhole).hom) (CommRingCat.Hom.hom (𝟙 C)) hsurj Hgraph
  exact (actual_second_affine_own_mark_top_kernel (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    t r M h0 D V a hmiss hwhole).trans hs.symm

end
end BiranII.OriginalFirstPhysicalSecondOwnGraphIdeal
