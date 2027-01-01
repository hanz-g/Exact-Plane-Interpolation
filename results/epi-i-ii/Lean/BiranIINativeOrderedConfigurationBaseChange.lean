import BiranIINativeUniversalOrderedBlowup
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Base change of the actual ordered configuration ambient preserves
every literal marked section. The canonical ambient projection is
Cartesian, and the actual intersection center pulls back to the
intersection center of the identical ordered labels, for any base
change morphism. -/
namespace BiranII.NativeOrderedConfigurationBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeUniversalOrderedBlowup
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable {X S T T' : Scheme.{u}}

theorem actual_native_ordered_configuration_basechange
    (p : X ⟶ S) [IsSeparated p] (n : ℕ)
    (t : T ⟶ orderedPower p n)
    (ht : ∀ x : T, t x ∈ orderedDistinctOpen p n) (g : T' ⟶ T) :
    let Y := orderedConfigurationAmbient p n t
    let Y' := orderedConfigurationAmbient p n (g ≫ t)
    let π := orderedConfigurationAmbientGround p n t
    let π' := orderedConfigurationAmbientGround p n (g ≫ t)
    let q := orderedConfigurationAmbientOriginal p n t
    let q' := orderedConfigurationAmbientOriginal p n (g ≫ t)
    let m (i : Fin n) := orderedConfigurationSection p n t i
    let m' (i : Fin n) := orderedConfigurationSection p n (g ≫ t) i
    ∃ α : Y' ⟶ Y,
      IsPullback α π' π g ∧ α ≫ q = q' ∧
      (∀ i, m' i ≫ α = g ≫ m i) ∧
      (∀ i, (m' i).ker = (m i).ker.comap α) ∧
      (⨅ i, (m' i).ker) = (⨅ i, (m i).ker).comap α := by
  classical
  intro Y Y' π π' q q' m m'
  let h := orderedConfigurationGround p n t
  let h' := orderedConfigurationGround p n (g ≫ t)
  have hGround : h' = g ≫ h := Category.assoc _ _ _
  let α : Y' ⟶ Y := pullback.lift q' (π' ≫ g) (by
    rw [Category.assoc,← hGround]
    exact pullback.condition)
  have hαQ : α ≫ q = q' := pullback.lift_fst _ _ _
  have hαπ : α ≫ π = π' ≫ g := pullback.lift_snd _ _ _
  have hOuter : IsPullback (α ≫ q) π' p (g ≫ h) := by
    rw [hαQ,← hGround]
    exact IsPullback.of_hasPullback p h'
  have hPB : IsPullback α π' π g :=
    IsPullback.of_right hOuter hαπ (IsPullback.of_hasPullback p h)
  have ht' : ∀ x : T', (g ≫ t) x ∈ orderedDistinctOpen p n := fun x => ht (g x)
  have hOld := actual_native_ordered_configuration_test_center p n t ht
  have hNew := actual_native_ordered_configuration_test_center p n (g ≫ t) ht'
  have hM (i : Fin n) : m' i ≫ α = g ≫ m i := by
    apply pullback.hom_ext
    · change (m' i ≫ α) ≫ q = (g ≫ m i) ≫ q
      calc
        _ = m' i ≫ q' := by rw [Category.assoc,hαQ]
        _ = (g ≫ t) ≫ orderedProjection p n i := hNew.2.1 i
        _ = g ≫ (t ≫ orderedProjection p n i) := Category.assoc _ _ _
        _ = g ≫ (m i ≫ q) := congrArg (fun a => g ≫ a) (hOld.2.1 i).symm
        _ = _ := (Category.assoc _ _ _).symm
    · change (m' i ≫ α) ≫ π = (g ≫ m i) ≫ π
      have hOldS : m i ≫ π = 𝟙 T := hOld.1 i
      have hNewS : m' i ≫ π' = 𝟙 T' := hNew.1 i
      calc
        _ = (m' i ≫ π') ≫ g := by rw [Category.assoc,hαπ,Category.assoc]
        _ = g := by rw [hNewS,Category.id_comp]
        _ = _ := by rw [Category.assoc,hOldS,Category.comp_id]
  let _ : ∀ i, IsClosedImmersion (m i) := hOld.2.2.1
  have hK (i : Fin n) : (m' i).ker = (m i).ker.comap α := by
    have hm : IsPullback (m' i ≫ π') g g (m i ≫ π) := by
      rw [hNew.1 i,hOld.1 i]
      exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
    exact ker_eq_comap_of_isPullback (m i) (IsPullback.of_right hm (hM i) hPB.flip)
  have hI : (⨅ i, (m' i).ker) = (⨅ i, (m i).ker).comap α := by
    have hOldProd : (⨅ i, (m i).ker) = ∏ i, (m i).ker := hOld.2.2.2.2.1
    have hNewProd : (⨅ i, (m' i).ker) = ∏ i, (m' i).ker := hNew.2.2.2.2.1
    rw [hOldProd,hNewProd,comap_prod]
    exact Finset.prod_congr rfl (fun i _ => hK i)
  exact ⟨α,hPB,hαQ,hM,hK,hI⟩

end
end BiranII.NativeOrderedConfigurationBaseChange
