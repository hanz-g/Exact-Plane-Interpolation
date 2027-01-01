import EPIPaperIOriginalBoundedSectionFaithful
import EPIPaperIOriginalX0StructureTopFromSquare
import EPIPaperIOriginalX0NativePullbackSectionsBijective
import EPIPaperIOriginalReverseH0NativeKernel

/-! The previously verified native lift from atSites is injective already
from its true X₀ over-plane square. This does not use OD05 or the global
basis-local comparison needed for surjectivity. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalAtSitesNativeH0Injectivity

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneFixedDegreeSection EPIPaperI.OriginalBoundedSectionFaithful
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalX0StructureTopFromSquare
open EPIPaperI.OriginalX0NativePullbackSectionsBijective

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the comparison we apply the base coefficient coordinate only after
restriction to D₊X₀; equality there is already enough. -/
theorem original_atSites_to_native_H0_injective_from_X₀
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*} [Fintype ι]
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
    (p : ι → K × K) (n : ι → ℕ) (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (D : ℕ) :
    Function.Injective (originalAtSites_to_native_H0 π J p n e hπ hI hp hW D) := by
  intro c d h
  let U := originalOpen K
  let V := chartPreimage π
  let T : Y.Opens := ⊤
  let q := closedUnit π J D
  let b : V ⟶ T := homOfLE le_top
  let a : U ⟶ (⊤ : (originalPlane K).Opens) := homOfLE le_top
  let L := Proj.twistingSheaf (grade K) (D : ℤ)
  let inc := (kernel.ι q).app T
  have hh : pulledFixedDegreeSection π D c.val = pulledFixedDegreeSection π D d.val :=
    (originalAtSites_to_native_H0_inclusion π J p n e hπ hI hp hW D c).symm.trans
      ((congrArg inc h).trans (originalAtSites_to_native_H0_inclusion π J p n e hπ hI hp hW D d))
  let P := EPI.PolynomialJet.polynomial K (D + 1) c.val
  let Q := EPI.PolynomialJet.polynomial K (D + 1) d.val
  let hP := EPI.PolynomialJet.polynomial_degree c.val
  let hQ := EPI.PolynomialJet.polynomial_degree d.val
  let sP := sectionFromBounded K D P hP
  let sQ := sectionFromBounded K D Q hQ
  have hs : pullAtTop π D sP = pullAtTop π D sQ := hh
  have hhU : pullAt π D U (L.presheaf.map a.op sP) = pullAt π D U (L.presheaf.map a.op sQ) :=
    (pullAtTop_restrict₀ π D sP).symm.trans
      ((congrArg (fun s : Γ(pulledTwist π D, T) => (pulledTwist π D).presheaf.map b.op s) hs).trans
        (pullAtTop_restrict₀ π D sQ))
  have hApp : IsIso (π.app U) :=
    original_structure_app_isIso_on_whole_X₀_from_marked_square π p e hπ
  have hu : L.presheaf.map a.op sP = L.presheaf.map a.op sQ :=
    (original_pullAt_bijective_on_X₀_subopen π D U le_rfl hApp).1 hhU
  exact Subtype.ext ((EPI.PolynomialJet.polynomial_injective K (D + 1))
    (original_sectionFromBounded_restriction_eq_implies_same_polynomial D P Q hP hQ hu))

end EPIPaperI.OriginalAtSitesNativeH0Injectivity
