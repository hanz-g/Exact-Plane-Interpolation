import EPIPaperICommonNormalPencilTransport093
import EPIConormalExtensionClass

/-! Paper I, Section 2. Prescribing a non-split conormal sequence on the marked rational curve. -/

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
/-! Fix both ends of the transported conormal row on the parametrization. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {X Y : Scheme.{u}} (D : InvertibleSheaf Y) (e : X ≅ Y)

/-- Twist the conormal sequence by the dual of the conormal
line, then use the given parametrization of the closed curve. -/
def fromConormal : Y.Modules ≌ X.Modules :=
  D.tensorRightDualEquivalence.trans (Scheme.Modules.pullback e.hom).asEquivalence

def leftIdentification :
    (Scheme.Modules.pullback e.hom).obj D.obj.dual ≅
      (fromConormal D e).functor.obj (unitLine Y) :=
  (Scheme.Modules.pullback e.hom).mapIso (LineExtension.unitor D).symm

def rightIdentification : unitLine X ≅ (fromConormal D e).functor.obj D.obj :=
  (pullbackObjUnitIso e.hom).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso (LineExtension.trivialization D)
end

section
/-! A nonzero conormal class on the actual Cartier divisor realizing the exact pencil. -/
variable {X : Scheme.{u}} {I : X.IdealSheafData} (h : I.IsEffectiveCartier)
  (e : EPIPaperI.OriginalBinaryHomTwistedSections.J K ≅ I.subscheme)
  (l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal I))
variable (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩))
include hCover hBasis

def normalOfConormal (S : conormalRows I) : NormalRow K :=
  onCurve (fromConormal (conormalBundle h) e)
    (l ≪≫ leftIdentification (conormalBundle h) e)
    (rightIdentification (conormalBundle h) e) S

def OrderedPencil (N : NormalRow K) : Prop :=
  (∃ g : N.E ≅ Balanced K, N.i ≫ g.hom = eulerLeft Q₀ Q₁ h₀ h₁ ∧
      g.hom ≫ eulerRight Q₀ Q₁ h₀ h₁ = N.p) ∧ realizes Q₀ Q₁ h₀ h₁ N

theorem conormal_target :
    ∃ D : conormalRows I, (¬ ∃ r : conormal I ⟶ D.E, r ≫ D.p = 𝟙 _) ∧
      ∀ S : conormalRows I, S.Same D →
        OrderedPencil Q₀ Q₁ h₀ h₁ (normalOfConormal h e l S) :=
  prescribe (fromConormal (conormalBundle h) e)
    (l ≪≫ leftIdentification (conormalBundle h) e)
    (rightIdentification (conormalBundle h) e) Q₀ Q₁ h₀ h₁ hCover hBasis
end

end
end EPI.Incidence.Coble.NormalPencil
