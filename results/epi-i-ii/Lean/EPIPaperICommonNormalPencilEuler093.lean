import EPIPaperIOriginalBinaryNormalPrescribedPencilImage
import EPIExtensionClassification
import EPIPaperIOriginalBinaryEulerObstructionNonzero

/-! Paper I, Section 2. The unit boundary specifies the entire ordered row and the image on twisted sections. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K]

section
/-! The normal obstruction is a complete invariant with both end maps fixed. -/
variable {N N' : (J K).Modules}

/-- For an extension with target the unit sheaf, the obstruction
of the unit section specifies both arrows, not just the middle object. -/
theorem unit_class_identifies
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (h : (ShortComplex.mk i p hi).ShortExact)
    (i' : L K (-4) ⟶ N') (p' : N' ⟶ O K)
    (hi' : i' ≫ p' = 0) (h' : (ShortComplex.mk i' p' hi').ShortExact) :
    originalBinaryNormalObstructionClass K i p hi h =
        originalBinaryNormalObstructionClass K i' p' hi' h' ↔
      ∃ e : N ≅ N', i ≫ e.hom = i' ∧ e.hom ≫ p' = p := by
  let R : ExtRow (L K (-4)) (O K) := ⟨N,i,p,hi,h⟩
  let S : ExtRow (L K (-4)) (O K) := ⟨N',i',p',hi',h'⟩
  exact (ExtRow.same_iff (F:=CategoryTheory.Equivalence.refl)
    (Iso.refl (O K)) R S).symm
end

section
/-! Take the connecting class of the whole row and use uniform sheaf names. -/
variable {N N' : (J K).Modules}

/-- The obstruction of a row with fixed end terms, expressed as a
function of the short exact row. -/
abbrev NormalRow (K : Type u) [Field K] := ExtRow (L K (-4)) (O K)

def unitClass (R : NormalRow K) :=
  originalBinaryNormalObstructionClass K R.i R.p R.w R.short

theorem row_iso {R S : NormalRow K} (h : unitClass R = unitClass S) :
    R.Same S :=
  (unit_class_identifies R.i R.p R.w R.short S.i S.p S.w S.short).mp h

abbrev Balanced (K : Type u) [Field K] : (J K).Modules := L K (-2) ⊞ L K (-2)

def eulerLeft (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2) :
    L K (-4) ⟶ Balanced K := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁

def eulerRight (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2) :
    Balanced K ⟶ O K := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
end

section
/-! Normalize the velocity by the unit obstruction of the ordered row. -/
open EPIPaperI.OriginalBinaryEulerObstructionNonzero
variable (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
include hCover

theorem euler_nonzero :
    ∃ (z : eulerLeft Q₀ Q₁ h₀ h₁ ≫ eulerRight Q₀ Q₁ h₀ h₁ = 0)
      (h : (ShortComplex.mk _ _ z).ShortExact),
      unitClass (K:=K) ⟨Balanced K,eulerLeft Q₀ Q₁ h₀ h₁,eulerRight Q₀ Q₁ h₀ h₁,z,h⟩ ≠ 0 :=
  original_binary_quadratic_euler_obstruction_nonzero K Q₀ Q₁ h₀ h₁ hCover

def eulerRow : NormalRow K :=
  ⟨Balanced K,eulerLeft Q₀ Q₁ h₀ h₁,eulerRight Q₀ Q₁ h₀ h₁,
    (euler_nonzero Q₀ Q₁ h₀ h₁ hCover).choose,(euler_nonzero Q₀ Q₁ h₀ h₁ hCover).choose_spec.choose⟩

theorem eulerRow_ne : unitClass (eulerRow Q₀ Q₁ h₀ h₁ hCover) ≠ 0 :=
  (euler_nonzero Q₀ Q₁ h₀ h₁ hCover).choose_spec.choose_spec

theorem normalized_balance (R : NormalRow K)
    (h : unitClass R = unitClass (eulerRow Q₀ Q₁ h₀ h₁ hCover)) :
    ∃ e : R.E ≅ Balanced K, R.i ≫ e.hom = eulerLeft Q₀ Q₁ h₀ h₁ ∧
        e.hom ≫ eulerRight Q₀ Q₁ h₀ h₁ = R.p := row_iso h
end

section
/-! The class pins the ordered span and the rank on actual twisted sections. -/
open EPIPaperI.OriginalBinaryNormalPrescribedPencilImage
open EPIPaperI.OriginalBinaryTwistedNormalRow
variable (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩))
include hBasis

def realizes (R : NormalRow K) : Prop :=
  let X := J K
  let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
  let F := nativeActualGroundSectionsMap K (actualTwistedQuotient K R.p)
  F.range = Submodule.span K (Set.range (fun j : Fin 2 =>
    if j = 0 then qSection K Q₀ h₀ else qSection K Q₁ h₁)) ∧
    Module.finrank K F.range = 2

theorem normalized_image (R : NormalRow K)
    (h : unitClass R = unitClass (eulerRow Q₀ Q₁ h₀ h₁ hCover)) :
    realizes Q₀ Q₁ h₀ h₁ R := by
  obtain ⟨hz,ts⟩ := original_binary_twisted_normal_row_shortExact K R.i R.p R.w R.short
  let E := eulerRow Q₀ Q₁ h₀ h₁ hCover
  exact original_binary_normal_prescribed_pencil_image_of_projective_euler_class
    K R.i R.p R.w R.short hz ts Q₀ Q₁ h₀ h₁ hCover hBasis E.w E.short 1
    (by rw [one_smul]; exact h) one_ne_zero
end

end
end EPI.Incidence.Coble.NormalPencil
