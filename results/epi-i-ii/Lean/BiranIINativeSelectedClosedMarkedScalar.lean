import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Literal base change of a true closed marked section along the
selected scalar arrow. The resulting mark has the actual pullback
kernel and same coefficient section, not an arbitrarily chosen point. -/
namespace BiranII.NativeSelectedClosedMarkedScalar
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_selected_closed_mark
    {Y S S' : Scheme.{u}} (r : Y ⟶ S) (a : S' ⟶ S)
    (m : S ⟶ Y) [IsClosedImmersion m] (hm : m ≫ r = 𝟙 S) :
    let E := pullback r a
    let e : E ⟶ Y := pullback.fst r a
    let g : E ⟶ S' := pullback.snd r a
    ∃ q : S' ⟶ E, IsPullback q a e m ∧ q ≫ g = 𝟙 S' ∧
      IsClosedImmersion q ∧ q.ker = m.ker.comap e := by
  intro E e g
  have HE : IsPullback g e a r := (IsPullback.of_hasPullback r a).flip
  have HR : IsPullback (𝟙 S') a a (m ≫ r) := by
    rw [hm]
    exact IsPullback.of_id_fst
  let q : S' ⟶ E := HE.lift (𝟙 S') (a ≫ m)
    (HR.w.trans (Category.assoc a m r).symm)
  have HQ : IsPullback q a e m := HR.of_right' HE
  have hGround : q ≫ g = 𝟙 S' := HE.lift_fst _ _ _
  have hC : IsClosedImmersion q :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) HQ.flip inferInstance
  have hK : q.ker = m.ker.comap e := by
    rw [← HQ.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact ⟨q,HQ,hGround,hC,hK⟩

theorem actual_native_selected_weighted_closed_marks
    {Y S S' : Scheme.{u}} (r : Y ⟶ S) (a : S' ⟶ S)
    {ι : Type v} (m : ι → (S ⟶ Y))
    (hm : ∀ i, m i ≫ r = 𝟙 S) [∀ i, IsClosedImmersion (m i)]
    (s : Finset ι) (w : ι → ℕ) :
    let E := pullback r a
    let e : E ⟶ Y := pullback.fst r a
    let g : E ⟶ S' := pullback.snd r a
    ∃ q : ι → (S' ⟶ E),
      (∀ i, IsPullback (q i) a e (m i) ∧ q i ≫ g = 𝟙 S' ∧
        IsClosedImmersion (q i) ∧ (q i).ker = (m i).ker.comap e) ∧
      ((∏ i ∈ s, (m i).ker ^ w i).comap e) = ∏ i ∈ s, (q i).ker ^ w i := by
  classical
  intro E e g
  have h (i : ι) := actual_native_selected_closed_mark r a (m i) (hm i)
  choose q hq using h
  refine ⟨q,hq,?_⟩
  rw [comap_prod]
  simp only [comap_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [(hq i).2.2.2]

end
end BiranII.NativeSelectedClosedMarkedScalar
