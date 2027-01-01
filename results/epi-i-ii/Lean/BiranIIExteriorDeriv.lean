import BiranIIExteriorLeibniz
import BiranIIDualUnique
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.Dimension.Free

/-! At a rational point of a standard smooth surface chart, the point
Leibniz rule in the finite-rank argument is exactly a derivation into
the residue field; no local coordinates have to be chosen in advance. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

theorem ex_tangent [Nontrivial A] [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]
    (p : A →ₐ[K] K) : dimensionTwo p := by
  let _ : Algebra.IsStandardSmooth K A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2
  have h : finrank A Ω[A⁄K] = 2 := Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 2)
  let b := Module.finBasisOfFinrankEq A Ω[A⁄K] h
  let _ : Algebra A K := p.toAlgebra
  let _ : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
  let f : Derivation K A K ≃ₗ[A] (Fin 2 → K) :=
    (KaehlerDifferential.linearMapEquivDerivation K A (M := K)).symm.trans
      (b.constr (M' := K) A).symm
  let g : tangent p ≃ₗ[K] (Fin 2 → K) :=
    (ex_deriv_equiv p (fun _ => rfl)).trans (f.restrictScalars K)
  refine ⟨Module.Finite.of_surjective g.symm.toLinearMap g.symm.surjective, ?_⟩
  rw [g.finrank_eq,Module.finrank_pi,Fintype.card_fin]

end
end BiranII
