import EPIPaperIModifiedOff

/-! Recovering any closed subscheme on the unaffected fibre and its embedding, as two Cartesian squares. -/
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

variable {X Y Z B : Scheme.{u}} {I D : X.IdealSheafData} {E : Y.IdealSheafData}
variable {g : Y ⟶ X} {π : X ⟶ B} {σ : Z ⟶ B} {f : Y ⟶ Z}

theorem closed_over (e : D.comap g = E) :
    ∃ j, IsPullback E.subschemeι j g D.subschemeι := by
  subst E
  exact ⟨_,isPullback_of_isClosedImmersion _ _ _ _
    (subschemeMap_subschemeι _ _ _ (D.le_map_comap g)).symm (by rw [ker_subschemeι,ker_subschemeι])⟩

theorem lift_unique {l : Y ⟶ I.blowup} (b : IsPullback (𝟙 Y) l g I.blowupToBase)
    (d : Z ⟶ Y) (m : Z ⟶ I.blowup) (w : d ≫ g = m ≫ I.blowupToBase) : d ≫ l = m := by
  have u : b.lift d m w = d := by simpa only [Category.comp_id] using b.lift_fst d m w
  exact u ▸ (show b.lift d m w ≫ l = m from b.lift_snd d m w)

theorem cartesian (I : X.IdealSheafData)
    {l : Y ⟶ I.blowup} (b : IsPullback (𝟙 Y) l g I.blowupToBase)
    (h : ∀ y : Y, g y ∉ I.support) (e : D.comap g = E) :
    ∃ m, IsPullback E.subschemeι m l (modified I D) := by
  obtain ⟨j,s⟩ := closed_over e
  have w : ∀ x : E.subscheme, j x ∉ (I.comap D.subschemeι).support := by
    rw [support_comap]
    intro x
    change D.subschemeι (j x) ∉ I.support
    rw [← Scheme.Hom.comp_apply,← s.w,Scheme.Hom.comp_apply]
    exact h _
  obtain ⟨m,r⟩ := away _ _ w
  have a := r.paste_horiz s
  rw [Category.id_comp,← I.blowupMap_blowupToBase] at a
  have u := lift_unique b E.subschemeι (m ≫ modified I D)
    (by rw [Category.assoc];exact a.w)
  exact ⟨m,(IsPullback.of_bot (by rw [Category.comp_id]; exact a.flip) u.symm b.flip).flip⟩

end
end EPI.Incidence.Coble.ModifiedFamily
