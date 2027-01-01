import EPIPaperICommonSymmetricLinearLift

/-! Transport weighted sections  along an isomorphism of rows. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable (K : Type u) [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {V' : X.Modules} [V'.IsQuasicoherent] {j' : 𝟙_ X.Modules ⟶ V'} {q' : V' ⟶ M.obj} {z' : j' ≫ q' = 0}


theorem row_injection (a : (ShortComplex.mk j q z).ShortExact)
    (g : V ≅ V') (p : j ≫ g.hom = j') (r : g.hom ≫ q' = q)
    (I : X.IdealSheafData) (u : ℕ → ℕ) (m : ℕ) (T : X.Modules) :
    ∃ e : sections K j q I u m T →ₗ[K] sections K j' q' I u m T, Function.Injective e := by
  have l : g.inv ≫ q = q' := by rw [← r,Iso.inv_hom_id_assoc]
  let e : sections K j q I u m T →ₗ[K] sections K j' q' I u m T :=
    (linear K (project g.hom m T)).restrict (fun _ hs => match_weighted a g p l hs)
  let i := ((sectionsFunctor (⊤ : X.Opens)).mapIso ((symTwist X m T).mapIso g)).toLinearEquiv
  exact ⟨e,fun _ _ r => Subtype.ext (i.injective (congrArg Subtype.val r))⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
