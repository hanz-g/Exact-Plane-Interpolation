import EPIPaperIOriginalBinaryNormalProjectiveClassSectionImage
import EPIPaperIOriginalBinaryEulerTwistedPencilImage

/-! Paper I, Lemma 2.4, literal ordered quadratic pencil. Compare the actual native geometric
normal row with the actual Euler row of any given independent base-point-free pair. Equality of
the native unit obstruction classes up to a nonzero scalar gives, by the actual section-image
comparison, the very same ordered pencil as literal homogeneous quadratic sections, of dimension
two. The geometric class identity is an input; the Euler untwisted exactness proof is the
already available native base-point-free Euler theorem, and the Euler twisted row is constructed
here by the exact existing image theorem. -/
namespace EPIPaperI.OriginalBinaryNormalPrescribedPencilImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open EPIPaperI.OriginalBinaryNormalProjectiveClassBoundary
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryEulerTwistedPencilImage
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_prescribed_pencil_image_of_projective_euler_class
    (K : Type u) [Field K] {N : (J K).Modules}
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact)
    (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    let iE := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
    let pE := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
    ∀ (hiE : iE ≫ pE = 0) (hE : (ShortComplex.mk iE pE hiE).ShortExact)
      (c : K),
      originalBinaryNormalObstructionClass K i p hi hN =
        c • originalBinaryNormalObstructionClass K iE pE hiE hE →
      c ≠ 0 →
      let F := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
      F.range = Submodule.span K (Set.range (fun j : Fin 2 =>
        if j = 0 then qSection K Q₀ h₀ else qSection K Q₁ h₁)) ∧
        Module.finrank K F.range = 2 := by
  intro X overX iE pE hiE hE c hClass hc
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  obtain ⟨hzE,hSE,hPencil⟩ := original_binary_euler_twisted_quotient_exact_pencil K
    Q₀ Q₁ h₀ h₁ hCover hBasis
  let FN := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
  let FE := nativeActualGroundSectionsMap K (actualTwistedQuotient K pE)
  let S := Submodule.span K (Set.range (fun j : Fin 2 =>
    if j = 0 then qSection K Q₀ h₀ else qSection K Q₁ h₁))
  obtain ⟨_,_,_,hSpan,hRank,_,_⟩ := hPencil
  have hSame : FN.range = FE.range :=
    original_binary_normal_section_image_projective_class K i p hi hN hz hS
      iE pE hiE hE hzE hSE c hClass hc
  have hSpan' : FE.range = S := hSpan
  have hRank' : Module.finrank K FE.range = 2 := hRank
  change FN.range = S ∧ Module.finrank K FN.range = 2
  exact ⟨hSame.trans hSpan',
    (congrArg (fun U : Submodule K Γ(L K 2,⊤) => Module.finrank K U) hSame).trans hRank'⟩

end
end EPIPaperI.OriginalBinaryNormalPrescribedPencilImage
