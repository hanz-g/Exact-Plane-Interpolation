import EPIPaperICommonNormalPencilModel093
import EPIPaperICommonNormalPencilGenus093
import EPIPaperIRealizedOnBlowup

/-! Paper I, Section 2. From an arbitrary prime ten-nodal sextic to a family realizing every
ordered pencil on its parametrization. -/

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
/-! A single moving surface family works for all parametrizations and all ordered quadratic pencils. -/
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable {f : EPIOneMarkedRees.R K}
variable {R : Type u} [CommRing R]

/-- The family and all of its slices are fixed before the parametrization
and the two generators are chosen. -/
theorem on_family [IsAlgClosed K] (s : Actual v J f) (p : Prime f) (nodes : ∀ i, SplitPolar (v i) f)
    (C : Realized K (strict v J)) (F : TangentBase.Family v R) :
  ∃ (A : Reduction F.b F.σ v) (P : ∀ w, TangentBase.Slice F A w),
    ∀ (e : Proj (graded K 1) ≅ C.ideal.subscheme)
      (_hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1),
    ∃ l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
      ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (_hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
        AtVelocity C (fun w => (P w).model.direction) v f (target C e l Q₀ Q₁ h₀ h₁) := by
  obtain ⟨A⟩ := reduce_to F.sep F.atCentre
  let P := fun w => Classical.choice (TangentBase.slice F A w)
  exact ⟨A,P,on_sextic P s p nodes C⟩
end

section
/-! A prime actual sextic with ten ordinary nodes supplies all the geometric input for the first-order pencil. -/
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable [IsAlgClosed K] {f : EPIOneMarkedRees.R K}

/-- No rational parametrization or cohomological input is needed.
The actual equation determines the Cartier divisor and every parametrization
is allowed in the simultaneous pencil construction. -/
theorem normal_pencil (d : Function.Injective v) (s : Actual v J f) (p : Prime f) (nodes : ∀ i, SplitPolar (v i) f) :
    ∃ C : Realized K (strict v J), (planeEquiv d J C.section₀).val = f ∧
      IsIntegral C.ideal.subscheme ∧
      (∃ e : Proj (graded K 1) ≅ C.ideal.subscheme,
        e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1) ∧
      Nonempty (TangentBase.Family v (TangentBase.Ring K)) ∧
      ∀ {R : Type u} [CommRing R] (F : TangentBase.Family v R),
      ∃ (A : Reduction F.b F.σ v) (P : ∀ w, TangentBase.Slice F A w),
        ∀ (e : Proj (graded K 1) ≅ C.ideal.subscheme)
          (_hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1),
        ∃ l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
          ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
        (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
        (_hBasis : LinearIndependent K (fun j : Fin 2 =>
          if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
            AtVelocity C (fun w => (P w).model.direction) v f (target C e l Q₀ Q₁ h₀ h₁) := by
  obtain ⟨C,hC⟩ := realize_equation d s (rigid d s p)
  exact ⟨C,hC,TwoWeights.Lift.integral_actual d s C p,parametrized d s p C,
    ⟨TangentBase.simultaneous d⟩,fun {_} _ => on_family s p nodes C⟩
end

end
end EPI.Incidence.Coble.NormalPencil
