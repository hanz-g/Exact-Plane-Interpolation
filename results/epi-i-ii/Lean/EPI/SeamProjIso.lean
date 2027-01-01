import EPI.SeamProjRead

/-! The affine coordinate algebra of every polynomial projective chart, including over the power series base. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (R : Type u) [CommRing R] (i : Fin (n+1))
def readAlg : LocalizationAt R i →ₐ[R] MvPolynomial (Fin n) R :=
  { affineRead R i with commutes' := read_scalar R i }

theorem read_normalized :
    (readAlg R i).comp (normalized R i) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,normalized,aeval_X]
  exact (read_ratio R i (i.succAbove j)).trans (free R i j)

theorem normalized_read :
    (normalized R i).comp (readAlg R i) = AlgHom.id R _ := by
  apply AlgHom.ext
  intro t
  obtain ⟨z,rfl⟩ := onto R i t
  exact congrArg (normalized R i) (DFunLike.congr_fun (read_normalized R i) z)

def chartIso : LocalizationAt R i ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom (readAlg R i) (normalized R i) (read_normalized R i)
    (normalized_read R i)

theorem chart_coordinate (j : Fin (n+1)) : chartIso R i (awayXRatio i j) = coords R i j :=
  read_ratio R i j

theorem to_chart (j : Fin n) :
    (chartIso R i).symm (X j) = awayXRatio i (i.succAbove j) := by
  apply (chartIso R i).injective
  rw [AlgEquiv.apply_symm_apply,chart_coordinate,free]

end
end EPI.Incidence.Coble.ProjCoordinates
