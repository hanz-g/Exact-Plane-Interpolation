import EPIPaperICommonOverlapChartFunctions

/-! I, §§7–8. Gluing a line by a unit on the intersection of two opens. Local trivializations on the actual scheme and quasicoherence. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}

section
/-! Construct the module by a pullback of the two actual direct images. Sections over either chart are determined by the corresponding projection. -/
open CategoryTheory.Limits
variable {f : Γ(X,U ⊓ O)}

theorem module_iso {R : Type u} [CommRing R] {A B : ModuleCat.{u} R} (l : A ⟶ B)
    (e : Function.Bijective l) : IsIso l := by
  have : Mono l := (ModuleCat.mono_iff_injective _).mpr e.1
  have : Epi l := (ModuleCat.epi_iff_surjective _).mpr e.2
  exact isIso_of_mono_of_epi l

abbrev line (f : Γ(X,U ⊓ O)) : X.Modules :=
  Limits.pullback (edge (inf_le_left : U ⊓ O ≤ U) 1) (edge (inf_le_right : U ⊓ O ≤ O) f)

abbrev left (f : Γ(X,U ⊓ O)) : line f ⟶ chart U :=
  pullback.fst _ _

abbrev right (f : Γ(X,U ⊓ O)) : line f ⟶ chart O :=
  pullback.snd _ _

theorem overlap_square (f : Γ(X,U ⊓ O)) :
    IsPullback (left f) (right f) (edge (inf_le_left : U ⊓ O ≤ U) 1)
      (edge (inf_le_right : U ⊓ O ≤ O) f) := IsPullback.of_hasPullback _ _

theorem left_iso (u : IsUnit f) (w : W ≤ U) :
    IsIso ((sectionsFunctor W).map (left f)) :=
  ((overlap_square f).map (sectionsFunctor W)).isIso_fst_of_isIso (module_iso _ (first_bijective u w))

theorem right_iso (f : Γ(X,U ⊓ O)) (w : W ≤ O) :
    IsIso ((sectionsFunctor W).map (right f)) :=
  ((overlap_square f).map (sectionsFunctor W)).isIso_snd_of_isIso
    (module_iso _ (second_bijective w))
end

section
/-! Actual local trivializations on both members of the cover, hence quasicoherence. -/
theorem iso_restrict (a : M ⟶ N) (t : ∀ W ≤ U, IsIso ((sectionsFunctor W).map a)) :
    IsIso ((restrictFunctor U.ι).map a) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro W
  have : IsIso ((sectionsFunctor W).map ((restrictFunctor U.ι).map a)) := by
    have := t _ (U.ι_image_le W)
    exact module_iso _ (ConcreteCategory.bijective_of_isIso
      ((sectionsFunctor (U.ι ''ᵁ W)).map a))
  exact (forget₂ (ModuleCat Γ(U.toScheme,W)) Ab).map_isIso
    ((sectionsFunctor W).map ((restrictFunctor U.ι).map a))

def trivial (a : M ⟶ chart U) (t : ∀ W ≤ U, IsIso ((sectionsFunctor W).map a)) :
    M.restrict U.ι ≅ unit U.toScheme := by
  have := iso_restrict a t
  exact asIso ((restrictFunctor U.ι).map a) ≪≫
    (restrictFunctorAdjCounitIso U.ι).app ((unit X).restrict U.ι) ≪≫ restrictUnitIso U.ι

theorem quasi_two (c : U ⊔ O = ⊤)
    (i : M.restrict U.ι ≅ unit U.toScheme) (j : M.restrict O.ι ≅ unit O.toScheme) :
    M.IsQuasicoherent := by
  let D : Bool → X.Opens := fun b => if b then O else U
  have v : ⨆ b, D b = ⊤ := by simpa [D,iSup_bool_eq,sup_comm] using c
  apply (M.isQuasicoherent_iff_of_iSup_eq_top _ v).mpr
  rintro (_ | _)
  · exact (SheafOfModules.isQuasicoherent.{u} U.toScheme.ringCatSheaf).prop_of_iso i.symm inferInstance
  exact (SheafOfModules.isQuasicoherent.{u} O.toScheme.ringCatSheaf).prop_of_iso j.symm inferInstance

theorem line_quasi {f : Γ(X,U ⊓ O)} (u : IsUnit f) (c : U ⊔ O = ⊤) :
    (line f).IsQuasicoherent :=
  quasi_two c (trivial (left f) (fun _ => left_iso u)) (trivial (right f) (fun _ => right_iso f))
end

end
end EPI.FastChain.Overlap
