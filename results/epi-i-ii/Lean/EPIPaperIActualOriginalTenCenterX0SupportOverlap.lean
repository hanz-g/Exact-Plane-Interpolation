import EPIPaperIActualOriginalTenCenterX0A743
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The support-complement overlap of the same original ten-point projective
center with its original X₀ chart. No new blowup or gluing is defined. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.SupportOverlap

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.A743

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The off-center open of the actual affine model, with the same indexed center. -/
def indexedX₀CenterComplement (a b : Fin 10 → K) : (affinePlane K).Opens :=
  ⟨(PrimeSpectrum.zeroLocus
    (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)) : Set (Poly₂ K)))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The complement of the projective center support pulls back to exactly
the off-center open of the same ten-point affine model. -/
theorem originalTen_centerComplement_preimage_X₀ (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    parameterization K ⁻¹ᵁ I.support.compl = indexedX₀CenterComplement a b := by
  let A := affinePlane K
  let R := CommRingCat.of (Poly₂ K)
  let φ := parameterization K
  let W : A.affineOpens := ⟨⊤, isAffineOpen_top A⟩
  let e := (Scheme.ΓSpecIso R).inv
  let J : Ideal (Poly₂ K) := EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i))
  let L : Ideal Γ(A, ⊤) := (I.comap φ).ideal W
  have hρ : L.comap e.hom = J := originalTen_centerIdeal_X₀_eq_A743 a b I hI
  have hcomap : ((I.comap φ).support : Set A) = φ ⁻¹' (I.support : Set (originalPlane K)) :=
    congrArg (fun Z : TopologicalSpace.Closeds A => (Z : Set A))
      (Scheme.IdealSheafData.support_comap I φ)
  have hlocal : ((I.comap φ).support : Set A) = A.zeroLocus (U := ⊤) L :=
    Set.ext fun x => Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := I.comap φ) (U := W) (show x ∈ W.val from trivial)
  have hρSet : e ⁻¹' (L : Set Γ(A, ⊤)) = (J : Set (Poly₂ K)) :=
    congrArg (fun M : Ideal (Poly₂ K) => (M : Set (Poly₂ K))) hρ
  have hΓ : A.zeroLocus (U := ⊤) L = PrimeSpectrum.zeroLocus (J : Set (Poly₂ K)) :=
    (AlgebraicGeometry.Spec_zeroLocus (R := R) (L : Set Γ(A, ⊤))).trans
      (congrArg PrimeSpectrum.zeroLocus hρSet)
  apply TopologicalSpace.Opens.ext
  change (φ ⁻¹' (I.support : Set (originalPlane K)))ᶜ =
    (PrimeSpectrum.zeroLocus (J : Set (Poly₂ K)))ᶜ
  exact congrArg (fun Z : Set A => Zᶜ) (hcomap.symm.trans (hlocal.trans hΓ))

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.SupportOverlap
