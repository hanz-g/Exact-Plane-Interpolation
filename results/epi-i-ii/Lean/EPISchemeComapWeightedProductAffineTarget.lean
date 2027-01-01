import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Products pull back along the actual arrow into an affine target. This
subcalculation uses the already installed OfIdealTop and not IdealSheaf.Comap. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

namespace EPI.SchemeComapWeightedProductAffineTarget

open Scheme.IdealSheafData
universe u v

private theorem ofIdealTop_weighted_product
    {X : Scheme.{u}} {ι : Type v} [Fintype ι]
    (I : ι → Ideal Γ(X, ⊤)) (n : ι → ℕ) :
    ofIdealTop (∏ i, I i ^ n i) = ∏ i, ofIdealTop (I i) ^ n i := by
  exact (ofIdealTop_prod Finset.univ (fun i => I i ^ n i)).trans
    (Finset.prod_congr rfl (fun i _ => ofIdealTop_pow (I i) (n i)))

theorem actual_comap_weighted_product_affine_target
    {X Z : Scheme.{u}} [IsAffine Z] {ι : Type v} [Fintype ι]
    (f : X ⟶ Z) (I : ι → Z.IdealSheafData) (n : ι → ℕ) :
    (∏ i, I i ^ n i).comap f = ∏ i, (I i).comap f ^ n i := by
  let A : ι → Ideal Γ(Z, ⊤) := fun i => equivOfIsAffine (I i)
  let ρ := f.appTop.hom
  have hA (i : ι) : ofIdealTop (A i) = I i := by
    simpa only [A, equivOfIsAffine_symm_apply] using
      (equivOfIsAffine.symm_apply_apply (I i))
  have hB : ofIdealTop (∏ i, A i ^ n i) = ∏ i, I i ^ n i :=
    (ofIdealTop_weighted_product A n).trans
      (Finset.prod_congr rfl (fun i _ =>
        congrArg (fun J : Z.IdealSheafData => J ^ n i) (hA i)))
  have hMap : (∏ i, A i ^ n i).map ρ = ∏ i, (A i).map ρ ^ n i :=
    (map_prod (Ideal.mapHom ρ) (fun i => A i ^ n i) Finset.univ).trans
      (Finset.prod_congr rfl (fun i _ => Ideal.map_pow ρ (A i) (n i)))
  have hSingle (i : ι) : ofIdealTop ((A i).map ρ) = (I i).comap f :=
    (comap_ofIdealTop (A i) f).symm.trans
      (congrArg (fun J : Z.IdealSheafData => J.comap f) (hA i))
  have hL : (∏ i, I i ^ n i).comap f =
      ofIdealTop ((∏ i, A i ^ n i).map ρ) :=
    (congrArg (fun J : Z.IdealSheafData => J.comap f) hB.symm).trans
      (comap_ofIdealTop (∏ i, A i ^ n i) f)
  have hR : ofIdealTop (∏ i, (A i).map ρ ^ n i) = ∏ i, (I i).comap f ^ n i :=
    (ofIdealTop_weighted_product (fun i => (A i).map ρ) n).trans
      (Finset.prod_congr rfl (fun i _ =>
        congrArg (fun J : X.IdealSheafData => J ^ n i) (hSingle i)))
  exact hL.trans ((congrArg (ofIdealTop (X := X)) hMap).trans hR)

end EPI.SchemeComapWeightedProductAffineTarget
