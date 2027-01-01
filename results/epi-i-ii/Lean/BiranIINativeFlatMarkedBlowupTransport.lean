import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! Flat base change of the literal marked ordinary blowup. The
comparison is the canonical native map on the given equal ideals,
with both actual base projections and every separately labelled
exceptional Cartier class preserved. This does not assert arbitrary
nonflat base change. -/
namespace BiranII.NativeFlatMarkedBlowupTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.LineBundleClass
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_flat_marked_blowup_transport
    {Y Y' T T' X : Scheme.{u}}
    (π : Y ⟶ T) (π' : Y' ⟶ T') (g : T' ⟶ T) [Flat g]
    (α : Y' ⟶ Y) (hPB : IsPullback α π' π g)
    (q : Y ⟶ X) (q' : Y' ⟶ X) (hαq : α ≫ q = q')
    (I : Y.IdealSheafData) (I' : Y'.IdealSheafData) (hI : I' = I.comap α)
    {ι : Type v} (m : ι → (T ⟶ Y)) (m' : ι → (T' ⟶ Y'))
    (hK : ∀ i, (m' i).ker = (m i).ker.comap α)
    (hCart : ∀ i, ((m i).ker.comap I.blowupToBase).IsEffectiveCartier)
    (hCart' : ∀ i, ((m' i).ker.comap I'.blowupToBase).IsEffectiveCartier) :
    let b := I.blowupMapOfEq hI
    IsPullback I'.blowupToBase b α I.blowupToBase ∧
    IsPullback b (I'.blowupToBase ≫ π') (I.blowupToBase ≫ π) g ∧
    b ≫ I.blowupToBase ≫ q = I'.blowupToBase ≫ q' ∧
    (∀ i, ((m i).ker.comap I.blowupToBase).comap b =
      (m' i).ker.comap I'.blowupToBase) ∧
    (∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback b (mk (hCart i).toInvertibleSheaf) =
      mk (hCart' i).toInvertibleSheaf) := by
  intro b
  let _ : Flat α := MorphismProperty.of_isPullback (P := @Flat) hPB.flip inferInstance
  have hNative : IsPullback I'.blowupToBase b α I.blowupToBase :=
    I.isPullback_blowupMapOfEq_of_flat hI
  have hb : b ≫ I.blowupToBase = I'.blowupToBase ≫ α :=
    I.blowupMapOfEq_blowupToBase hI
  have hOrig : b ≫ I.blowupToBase ≫ q = I'.blowupToBase ≫ q' := by
    calc
      _ = (b ≫ I.blowupToBase) ≫ q := (Category.assoc _ _ _).symm
      _ = (I'.blowupToBase ≫ α) ≫ q :=
        congrArg (fun a : I'.blowup ⟶ Y => a ≫ q) hb
      _ = I'.blowupToBase ≫ (α ≫ q) := Category.assoc _ _ _
      _ = _ := congrArg (fun a : Y' ⟶ X => I'.blowupToBase ≫ a) hαq
  have hEq (i : ι) : ((m i).ker.comap I.blowupToBase).comap b =
      (m' i).ker.comap I'.blowupToBase := by
    calc
      _ = (m i).ker.comap (b ≫ I.blowupToBase) := (comap_comp _ _ _).symm
      _ = (m i).ker.comap (I'.blowupToBase ≫ α) :=
        congrArg (fun a : I'.blowup ⟶ Y => (m i).ker.comap a) hb
      _ = ((m i).ker.comap α).comap I'.blowupToBase := comap_comp _ _ _
      _ = _ := congrArg (fun J : Y'.IdealSheafData => J.comap I'.blowupToBase) (hK i).symm
  refine ⟨hNative,hNative.flip.paste_vert hPB,hOrig,hEq,?_⟩
  intro i
  have hC : (((m i).ker.comap I.blowupToBase).comap b).IsEffectiveCartier :=
    (hEq i).symm ▸ hCart' i
  exact ((hCart i).pullback_mk_toInvertibleSheaf hC).trans
    (mk_toInvertibleSheaf_congr hC (hCart' i) (hEq i))

end
end BiranII.NativeFlatMarkedBlowupTransport
