import EPI.SeamProjComparison

/-! The two polynomial charts on the projective line. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
def single : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K := uniqueAlgEquiv K (Fin 1)

theorem single_X (i : Fin 1) : single K (X i) = Polynomial.X :=
  MvPolynomial.eval₂_X Polynomial.C (fun _ => Polynomial.X) i

theorem single_zero : single K (coords K (0:Fin 2) 1) = Polynomial.X :=
  (congrArg (single K) (free K (0:Fin 2) 0)).trans (single_X K 0)

theorem single_one : single K (coords K (1:Fin 2) 0) = Polynomial.X :=
  (congrArg (single K) (free K (1:Fin 2) 0)).trans (single_X K 0)

def standard (i : Fin 2) : Copies.SpecOf (Polynomial K) ⟶ space K 1 :=
  LineScheme.pull (single K).toAlgHom ≫ inclusion K i

instance open_standard (i : Fin 2) : IsOpenImmersion (standard K i) := by
  unfold standard
  infer_instance

theorem standard_range (i : Fin 2) :
    (standard K i).opensRange = (inclusion K i).opensRange := by
  unfold standard
  rw [Scheme.Hom.opensRange_comp_of_isIso]

theorem standard_base (i : Fin 2) :
    standard K i ≫ ground K 1 = LineScheme.structureMap K (Polynomial K) := by
  rw [standard,Category.assoc,inclusion_base]
  exact LineScheme.over_field (single K).toAlgHom

theorem standard_top :
    (standard K 0).opensRange ⊔ (standard K 1).opensRange = ⊤ := by
  rw [standard_range,standard_range]
  apply top_unique
  rw [← open_union K 1]
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

end
end EPI.Incidence.Coble.ProjCoordinates
