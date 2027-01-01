import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import Mathlib.Data.Fintype.BigOperators

/-! Native signed Picard transport of individually matched effective
Cartier ideals, with the actual first ideal pulled through the
actual second blowup. This is the algebraic part of the outer
mark-preserving comparison, separate from scheme reindexing. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_native_matched_total_marked_cartier_classes
    {S Y Z : Scheme.{u}}
    (f : Y ⟶ S) (L : Y.IdealSheafData)
    (g : Z ⟶ S) (e : L.blowup ≅ Z)
    (he : e.hom ≫ g = L.blowupToBase ≫ f)
    {A : Type v} {B : Type w} [Fintype A] [Fintype B] {s : ℕ}
    (σ : A ⊕ B ≃ Fin s)
    (I₁ : A → Y.IdealSheafData) (I₂ : B → L.blowup.IdealSheafData)
    (I : Fin s → Z.IdealSheafData)
    (hCart₁ : ∀ i, (I₁ i).IsEffectiveCartier)
    (hCart₂ : ∀ j, (I₂ j).IsEffectiveCartier)
    (hCart : ∀ t, (I t).IsEffectiveCartier)
    (hOld : ∀ i : A, (I (σ (.inl i))).comap e.hom = (I₁ i).comap L.blowupToBase)
    (hNew : ∀ j : B, (I (σ (.inr j))).comap e.hom = I₂ j)
    (H : LineBundleClass S) (d : ℤ) (a : A → ℤ) (b : B → ℤ) :
    LineBundleClass.pullback e.hom
      (LineBundleClass.pullback g H ^ d *
        ∏ t, mk (hCart t).toInvertibleSheaf ^ (Sum.elim a b (σ.symm t))) =
      LineBundleClass.pullback (L.blowupToBase ≫ f) H ^ d *
        (∏ i, LineBundleClass.pullback L.blowupToBase (mk (hCart₁ i).toInvertibleSheaf) ^ a i) *
        ∏ j, mk (hCart₂ j).toInvertibleSheaf ^ b j := by
  classical
  have hEL (i : A) :
      LineBundleClass.pullback e.hom (mk (hCart (σ (.inl i))).toInvertibleSheaf) =
        LineBundleClass.pullback L.blowupToBase (mk (hCart₁ i).toInvertibleSheaf) := by
    have hC : ((I₁ i).comap L.blowupToBase).IsEffectiveCartier :=
      (hCart₁ i).comap_blowupToBase L
    have hD : ((I (σ (.inl i))).comap e.hom).IsEffectiveCartier := (hOld i).symm ▸ hC
    exact ((hCart (σ (.inl i))).pullback_mk_toInvertibleSheaf hD).trans
      ((mk_toInvertibleSheaf_congr hD hC (hOld i)).trans
        ((hCart₁ i).pullback_mk_toInvertibleSheaf hC).symm)
  have hER (j : B) :
      LineBundleClass.pullback e.hom (mk (hCart (σ (.inr j))).toInvertibleSheaf) =
        mk (hCart₂ j).toInvertibleSheaf := by
    have hD : ((I (σ (.inr j))).comap e.hom).IsEffectiveCartier := (hNew j).symm ▸ hCart₂ j
    exact ((hCart (σ (.inr j))).pullback_mk_toInvertibleSheaf hD).trans
      (mk_toInvertibleSheaf_congr hD (hCart₂ j) (hNew j))
  let W (t : Fin s) := LineBundleClass.pullback e.hom
    (mk (hCart t).toInvertibleSheaf ^ (Sum.elim a b (σ.symm t)))
  have hProd : (∏ t : Fin s, W t) =
      (∏ i : A, LineBundleClass.pullback L.blowupToBase (mk (hCart₁ i).toInvertibleSheaf) ^ a i) *
      (∏ j : B, mk (hCart₂ j).toInvertibleSheaf ^ b j) := by
    rw [← σ.prod_comp W,Fintype.prod_sum_type]
    apply congrArg₂ (fun x y : LineBundleClass L.blowup => x*y)
    · apply Finset.prod_congr rfl
      intro i _
      simp only [W,Equiv.symm_apply_apply,Sum.elim_inl,LineBundleClass.pullback_zpow,hEL]
    · apply Finset.prod_congr rfl
      intro j _
      simp only [W,Equiv.symm_apply_apply,Sum.elim_inr,LineBundleClass.pullback_zpow,hER]
  have hMap : LineBundleClass.pullback e.hom
      (∏ t : Fin s, mk (hCart t).toInvertibleSheaf ^ (Sum.elim a b (σ.symm t))) =
        ∏ t : Fin s, W t :=
    map_prod (LineBundleClass.pullbackHom e.hom)
      (fun t => mk (hCart t).toInvertibleSheaf ^ (Sum.elim a b (σ.symm t))) Finset.univ
  rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_zpow,LineBundleClass.pullback_comp,he,hMap,hProd]
  exact (mul_assoc _ _ _).symm

end
end BiranII.JointOrdinary
