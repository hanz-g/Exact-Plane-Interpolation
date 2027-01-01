import EPIPaperICommonNormalPencilCoordinates093
import EPIPaperICommonNormalPencilConormal093
import EPIPaperICommonNormalPencilTangent093
import EPIPaperICommonNormalPencilDegree093

/-! Paper I, Section 2. Select a transverse formal line whose first-order conormal has the
prescribed split type, both arrows and section image. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! A transverse line and its true first-order conormal realizing both arrows and the pencil. -/
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {F : TangentBase.Family v R}
  {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)
  {f : EPIOneMarkedRees.R K} (C : Realized K (strict v J))
variable (e : EPIPaperI.OriginalBinaryHomTwistedSections.J K ≅ C.ideal.subscheme)
    (l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal))
variable (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩))
include hCover hBasis

def target : C.rows → Prop := fun S =>
  OrderedPencil Q₀ Q₁ h₀ h₁ (normalOfConormal (I:=C.ideal) C.cartier e l S)

theorem actual_pencil (mem : f ∈ sections v J)
    (onto : Function.Surjective (Normal.normal v f)) :
    AtVelocity C (fun w => (P w).model.direction) v f (target C e l Q₀ Q₁ h₀ h₁) := by
  obtain ⟨D,ns,k⟩ := conormal_target (I:=C.ideal) C.cartier e l Q₀ Q₁ h₀ h₁ hCover hBasis
  exact actual_prescribe P C mem onto D ns (target C e l Q₀ Q₁ h₀ h₁) k
end

section
/-! Paper I, Section 2. Direct normal realization for any irreducible sextic with ten ordinary nodes. -/
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable [IsAlgClosed K] {f : EPIOneMarkedRees.R K}
variable {R : Type u} [CommRing R] {F : TangentBase.Family v R}
  {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)


/-- For a fixed parametrization the choice of the line identification
does not depend on the pencil. The simultaneous model is also fixed. -/
theorem on_sextic (s : Actual v J f) (p : Prime f) (nodes : ∀ i, SplitPolar (v i) f)
    (C : Realized K (strict v J)) (e : Proj (graded K 1) ≅ C.ideal.subscheme)
    (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1) :
    ∃ l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
      ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (_hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
        AtVelocity C (fun w => (P w).model.direction) v f (target C e l Q₀ Q₁ h₀ h₁) := by
  obtain ⟨l⟩ := normal_minus_four F.distinct C e hg
  refine ⟨l,?_⟩
  intro Q₀ Q₁ h₀ h₁ hCover hBasis
  exact actual_pencil P C e l Q₀ Q₁ h₀ h₁ hCover hBasis s.mem
    (velocity_surjective F.distinct s p nodes)
end

end
end EPI.Incidence.Coble.NormalPencil
