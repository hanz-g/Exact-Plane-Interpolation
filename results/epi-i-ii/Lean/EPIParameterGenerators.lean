import EPILinearSliceCriterion

/-! Global equations of a closed immersion generate its kernel sheaf
jointly as morphisms, including for non-affine ambient schemes. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {X Y : Scheme.{u}} {ι : Type v} {A B : X.Modules} (i : Y ⟶ X)

def Generates {C : Type*} [Category* C] {P Q : C} (d : ι → (P ⟶ Q)) : Prop :=
  ∀ {T : C} (a b : Q ⟶ T), (∀ j, d j ≫ a = d j ≫ b) → a = b

variable (s : ι → Γ(X,⊤)) (m : A ⟶ line X) [Mono m] (d : ι → (line X ⟶ A))

theorem parameter_generates [IsClosedImmersion i]
    (h : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
    (hm : m ≫ quotient i = 0) (hd : ∀ j, d j ≫ m = globalSectionsSmul (line X) (s j)) :
    Generates d := by
  intro T a b hab
  apply hom_ext_of_isAffineOpen
  intro U hu
  ext x
  have k : m.app U x ∈ i.ker.ideal ⟨U,hu⟩ := by
    rw [Scheme.Hom.ker_apply]
    change i.app U (m.app U x) = 0
    refine (reduction_section i U (m.app U x)).symm.trans ?_
    change (Scheme.Modules.Hom.app (m ≫ quotient i) U) x = 0
    rw [hm,Scheme.Modules.Hom.zero_app]
    rfl
  rw [h,Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span] at k
  have gen : ∃ y : Γ(A,U), m.app U y = m.app U x ∧ a.app U y = b.app U y := by
    refine Submodule.span_induction (p := fun r _ =>
      ∃ y : Γ(A,U), m.app U y = r ∧ a.app U y = b.app U y) ?_ ?_ ?_ ?_ k
    · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      refine ⟨(d j).app U (1 : Γ(X,U)),?_,?_⟩
      · change (Scheme.Modules.Hom.app (d j ≫ m) U) (1 : Γ(X,U)) = _
        rw [hd,mul_section,mul_one]
        rfl
      · exact congrArg (fun t : line X ⟶ T => t.app U (1 : Γ(X,U))) (hab j)
    · exact ⟨0,map_zero _,(map_zero _).trans (map_zero _).symm⟩
    · rintro v w _ _ ⟨y,rfl,hy⟩ ⟨z,rfl,hz⟩
      exact ⟨y+z,map_add _ _ _,by rw [map_add,map_add,hy,hz]⟩
    · rintro c v _ ⟨y,rfl,hy⟩
      exact ⟨c • y,m.app_smul _ _,by rw [a.app_smul,b.app_smul,hy]⟩
  obtain ⟨y,he,hb⟩ := gen
  have u : Function.Injective (m.app U) :=
    (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor U).map_mono m)
  exact u he ▸ hb

end
end EPI.ExtRow
