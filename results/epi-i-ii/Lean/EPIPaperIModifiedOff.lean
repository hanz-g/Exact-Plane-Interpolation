import EPIPaperIModifiedFamily

/-! A morphism missing the center lifts without changing its domain. The lifted square is Cartesian, without any flatness assumption on the test scheme. -/
namespace EPI.Incidence.Coble.ModifiedFamily
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

variable {X Y Z B : Scheme.{u}} {I : X.IdealSheafData}

theorem away (I : X.IdealSheafData) (g : Y ⟶ X)
    (h : ∀ y : Y, g y ∉ I.support) :
    ∃ l : Y ⟶ I.blowup, IsPullback (𝟙 Y) l g I.blowupToBase := by
  let U : X.Opens := I.support.compl
  have d : Set.range g ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    exact h y
  let p := IsOpenImmersion.lift U.ι g d
  have t : p ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  let r := I.blowupToBase ∣_ U
  have b : IsPullback (𝟙 Y) (p ≫ inv r) p r :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have w := b.paste_vert (isPullback_morphismRestrict I.blowupToBase U)
  rw [t] at w
  exact ⟨_,w⟩

theorem same_fiber {π : X ⟶ B} {σ : Z ⟶ B} {g : Y ⟶ X} {f : Y ⟶ Z}
    (c : IsPullback f g σ π) (h : ∀ y : Y, g y ∉ I.support) :
    ∃ l : Y ⟶ I.blowup, l ≫ I.blowupToBase = g ∧
      IsPullback f l σ (I.blowupToBase ≫ π) := by
  obtain ⟨l,w⟩ := away I g h
  exact ⟨l,w.w.symm.trans (Category.id_comp _),by
    simpa only [Category.id_comp] using w.paste_horiz c⟩

end
end EPI.Incidence.Coble.ModifiedFamily
