import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Base change of an actual open étale crossing chart and subsequent
literal restriction to the center-free open of the named second cut. -/
namespace BiranII.ActualLocalEtaleChartBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_local_etale_chart_remains_etale_after_ground_change
    {F Z H T K P : Scheme.{u}}
    (a : F ⟶ Z) (q : F ⟶ K) (p : Z ⟶ T) (g : K ⟶ T)
    (j : H ⟶ Z) (η : H ⟶ P) (b : P ⟶ T)
    (HF : IsPullback a q p g) (h : j ≫ p = η ≫ b)
    [IsOpenImmersion j] [Etale η] :
    ∃ e : pullback a j ⟶ pullback b g,
      IsOpenImmersion (pullback.fst a j) ∧ Etale e ∧
      IsPullback (pullback.snd a j) e η (pullback.fst b g) ∧
      e ≫ pullback.snd b g = pullback.fst a j ≫ q := by
  let m : pullback a j ⟶ F := pullback.fst a j
  let n : pullback a j ⟶ H := pullback.snd a j
  let B : IsPullback m n a j := IsPullback.of_hasPullback a j
  have hOpen : IsOpenImmersion m :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) B.flip inferInstance
  have HP : IsPullback n (m ≫ q) (η ≫ b) g := by
    rw [← h]
    exact B.flip.paste_vert HF
  let Q : IsPullback (pullback.fst b g) (pullback.snd b g) b g :=
    IsPullback.of_hasPullback b g
  have he : (n ≫ η) ≫ b = (m ≫ q) ≫ g :=
    (Category.assoc n η b).trans HP.w
  let e : pullback a j ⟶ pullback b g := Q.lift (n ≫ η) (m ≫ q) he
  have ef : e ≫ pullback.fst b g = n ≫ η := Q.lift_fst _ _ _
  have es : e ≫ pullback.snd b g = m ≫ q := Q.lift_snd _ _ _
  have HP' : IsPullback n (e ≫ pullback.snd b g) (η ≫ b) g := by
    rw [es]
    exact HP
  have HE : IsPullback n e η (pullback.fst b g) := HP'.of_bot ef.symm Q
  exact ⟨e,hOpen,MorphismProperty.of_isPullback (P := @Etale) HE inferInstance,HE,es⟩

theorem actual_open_chart_lifts_over_off_center_iso
    {F Z H P : Scheme.{u}} (b : Z ⟶ F) (U : F.Opens) (j : H ⟶ F) (η : H ⟶ P)
    [IsOpenImmersion j] [Etale η] [IsIso (b ∣_ U)] :
    let V := j ⁻¹ᵁ U
    ∃ l : V.toScheme ⟶ Z,
      IsOpenImmersion l ∧ Etale (V.ι ≫ η) ∧ l ≫ b = V.ι ≫ j := by
  intro V
  let f : V.toScheme ⟶ U.toScheme := j ∣_ U
  let i : (b ⁻¹ᵁ U).toScheme ⟶ Z := (b ⁻¹ᵁ U).ι
  let l : V.toScheme ⟶ Z := (f ≫ inv (b ∣_ U)) ≫ i
  have hOpen : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion ((f ≫ inv (b ∣_ U)) ≫ i))
  have hEtale : Etale (V.ι ≫ η) := inferInstance
  have hl : l ≫ b = V.ι ≫ j :=
    calc
      l ≫ b = (f ≫ inv (b ∣_ U)) ≫ (i ≫ b) := Category.assoc _ _ _
      _ = (f ≫ inv (b ∣_ U)) ≫ ((b ∣_ U) ≫ U.ι) :=
        congrArg ((f ≫ inv (b ∣_ U)) ≫ ·) (morphismRestrict_ι b U).symm
      _ = f ≫ U.ι := by simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = V.ι ≫ j := morphismRestrict_ι j U
  exact ⟨l,hOpen,hEtale,hl⟩

end
end BiranII.ActualLocalEtaleChartBaseChange
