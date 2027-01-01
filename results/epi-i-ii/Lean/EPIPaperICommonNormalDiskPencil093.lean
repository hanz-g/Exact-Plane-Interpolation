import EPIPaperICommonNormalDiskTransverse093
import EPIPaperICommonNormalDualSextic093

/-! Paper I, Section 2. The balanced actual normal and its given pencil in the total space over K[[t]]. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! Choose a full disk for any ordered quadratic pencil, with both actual descriptions. -/
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable {f : EPIOneMarkedRees.R K}
variable (C : Realized K (strict v J))

/-- Keep the twist description for later use on the exceptional divisor,
as well as the direct description by the actual dual of the conormal. -/
theorem disk_target (d : Function.Injective v) (mem : f ∈ sections v J)
    (onto : Function.Surjective (Normal.normal v f))
    (e : Proj (graded K 1) ≅ C.ideal.subscheme)
    (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1) :
    ∃ l n : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
      ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (_hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
        InDisk v f C (fun S =>
          target C e l Q₀ Q₁ h₀ h₁ S ∧ OnActualDual (I:=C.ideal) C.cartier e n Q₀ Q₁ h₀ h₁ S) := by
  obtain ⟨l⟩ := normal_minus_four d C e hg
  obtain ⟨n,q⟩ := dual_target (I:=C.ideal) C.cartier e l
  refine ⟨l,n,?_⟩
  intro Q₀ Q₁ h₀ h₁ cover basis
  obtain ⟨D₀,ns,k⟩ := conormal_target (I:=C.ideal) C.cartier e l Q₀ Q₁ h₀ h₁ cover basis
  exact choose_disk C d mem onto D₀ ns _ (fun R t =>
    ⟨k R t,q Q₀ Q₁ h₀ h₁ cover basis R (k R t)⟩)
end

section
/-! Paper I, Lemma 2.4 before the additional blow-up, for every ten-nodal sextic and every
basepoint-free quadratic pencil. -/
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable {f : EPIOneMarkedRees.R K}

/-- Lemma 2.4 up through the normal pencil. The disk is a flat marked
blow-up over K[[t]], transverse at the given sextic, and the arrow to
the trivial line really comes from t. Its twisted image is the prescribed
pencil. Both identifications of the source line are uniform in the pencil. -/
theorem disk_pencil [IsAlgClosed K] (d : Function.Injective v)
    (s : Actual v J f) (p : Prime f) (nodes : ∀ i, SplitPolar (v i) f) :
    ∃ C : Realized K (strict v J), (planeEquiv d J C.section₀).val = f ∧
      IsIntegral C.ideal.subscheme ∧
      (∃ e : Proj (graded K 1) ≅ C.ideal.subscheme,
        e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1) ∧
      ∀ (e : Proj (graded K 1) ≅ C.ideal.subscheme)
        (_hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1),
        ∃ l n : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
          ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
        (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
        (_hBasis : LinearIndependent K (fun j : Fin 2 =>
          if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
            InDisk v f C (fun S =>
              target C e l Q₀ Q₁ h₀ h₁ S ∧ OnActualDual (I:=C.ideal) C.cartier e n Q₀ Q₁ h₀ h₁ S) := by
  obtain ⟨C,hC⟩ := realize_equation d s (rigid d s p)
  exact ⟨C,hC,TwoWeights.Lift.integral_actual d s C p,parametrized d s p C,
    disk_target C d s.mem (velocity_surjective d s p nodes)⟩
end

end
end EPI.Incidence.Coble.NormalPencil
