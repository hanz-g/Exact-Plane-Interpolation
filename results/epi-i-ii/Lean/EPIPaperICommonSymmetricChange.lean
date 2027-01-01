import EPIPaperICommonSymmetricOverlap
import EPIPaperICommonSymmetricScale

/-! The change between any two adapted bases on a restriction is triangular with invertible diagonal. -/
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

variable {j : D ⟶ V} {q : V ⟶ W}
variable {b : Pair V U} {b' : Pair V O}

theorem change (f : O ⟶ U) {e : LineFrame D U} {e' : LineFrame D O}
    (t : Adapted j q e b) (r : Adapted j q e' b') :
    ∃ (u c : Γ(X,O)ˣ) (z : Γ(X,O)),
      shrink V f (b false) = (u : Γ(X,O)) • b' false ∧
      shrink V f (b true) = (u : Γ(X,O)) • ((c : Γ(X,O)) • b' true + z • b' false) := by
  obtain ⟨u,l⟩ := (e.restrict f).ratio e'
  obtain ⟨a,y,p⟩ := t.second f r
  refine ⟨u,u⁻¹*a,(↑u⁻¹ : Γ(X,O)) * y,?_,?_⟩
  · have h : shrink V f (b false) = j.app O (e.restrict f).section₀ := by
      rw [← t.includes]
      exact (Hom.naturality_apply j f e.section₀).symm
    rw [h,l,← r.includes]
    exact ((sectionsFunctor O).map j).hom.map_smul _ _
  rw [p,Units.val_mul,smul_add,← mul_smul,← mul_smul,← mul_assoc,← mul_assoc,
    Units.mul_inv,one_mul,one_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
