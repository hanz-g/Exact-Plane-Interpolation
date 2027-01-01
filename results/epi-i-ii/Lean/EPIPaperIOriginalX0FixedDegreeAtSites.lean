import EPIPaperIOriginalChartZeroAffineReesConsumer
import EPIPaperIActualPlaneFixedDegreeSection
import EPI.NativeSections

/-! Same weighted original atSites, read on the true X₀ preimage. This
eliminates the coefficient-equality premise, not the geometric comparison. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0FixedDegreeAtSites

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalChartZeroAffineReesConsumer

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The true frame coefficient of the degree-D homogeneous representative
of the unchanged original layer polynomial. -/
def fixedDegreeCoefficient (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    Γ(originalPlane K, originalOpen K) :=
  originalX₀Coefficient K D (EPI.PolynomialJet.polynomial K (D + 1) c)
    (EPI.PolynomialJet.polynomial_degree c)

/-- No input asserting equality to the original layer polynomial is needed. -/
theorem fixedDegreeCoefficient_readback (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    originalOpenCoefficient (fixedDegreeCoefficient K D c) =
      EPI.PolynomialJet.polynomial K (D + 1) c := by
  let a := fixedDegreeCoefficient K D c
  let P := EPI.PolynomialJet.polynomial K (D + 1) c
  let E := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  have h : ((parameterization K).appLE (originalOpen K) ⊤
      (EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback.top_le_preimage_originalOpen K)).hom a = E.inv.hom P :=
    sectionFromBounded_originalCoefficient_appLE K D P (EPI.PolynomialJet.polynomial_degree c)
  have hE : E.hom.hom (E.inv.hom P) = P :=
    congrArg (fun f : CommRingCat.of (Poly₂ K) ⟶ CommRingCat.of (Poly₂ K) => f.hom P)
      E.inv_hom_id
  change E.hom.hom (((parameterization K).appLE (originalOpen K) ⊤
    (EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback.top_le_preimage_originalOpen K)).hom a) = P
  exact (congrArg E.hom.hom h).trans hE

variable {Y : Scheme.{u}} {ι : Type*} [Fintype ι]

/-- The true local closed-ring restriction of the fixed-degree pulled
coefficient vanishes iff the old weighted jet map vanishes. No global
closed-support or generation-by-frame hypothesis is used. -/
theorem same_original_closed_coefficient_zero_iff_atSites
    (π : Y ⟶ originalPlane K) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p) (J : Y.IdealSheafData)
    (hπ : (affineIntoOriginal π p e) ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    (J.subschemeι.app (preimage₀ π)).hom
        ((π.app (originalOpen K)).hom (fixedDegreeCoefficient K D c)) = 0 ↔
      BiranII.atSites n p (D + 1) c = 0 := by
  let a := fixedDegreeCoefficient K D c
  let f : Γ(Y, preimage₀ π) := (π.app (originalOpen K)).hom a
  have hk : f ∈ J.sections (preimage₀ π) ↔ (J.subschemeι.app (preimage₀ π)).hom f = 0 :=
    J.mem_sections_iff
  exact hk.symm.trans
    (original_coefficient_mem_iff_atSites π p e n J hπ hI hp D a c
      (fixedDegreeCoefficient_readback K D c))

end
end EPIPaperI.OriginalX0FixedDegreeAtSites
