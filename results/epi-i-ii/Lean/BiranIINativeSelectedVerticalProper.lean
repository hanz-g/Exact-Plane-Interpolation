import BiranIISecondRelativeReesProperCore

/-! The actual selected component projection is proper from its
literal marked affine Rees and off-center Cartesian cover. This proves
the quasi-compactness needed for the actual schematic/direct-image
contraction on the original p, without assuming it. -/
namespace BiranII.NativeSelectedVerticalProper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open BiranII.SecondRelativeReesProperCore
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

private theorem actual_cartesian_chart_projection_proper
    {X Y T S : Scheme.{u}} (p : X ⟶ Y) (q : T ⟶ S) (u : S ⟶ Y) (l : T ⟶ X)
    (H : IsPullback q l u p) (hq : IsProper q) : IsProper (pullback.snd p u) := by
  let e := H.flip.isoPullback
  have he : e.hom ≫ pullback.snd p u = q := H.flip.isoPullback_hom_snd
  have hq' : IsProper (e.hom ≫ pullback.snd p u) :=
    Eq.mpr (congrArg (fun a : T ⟶ S => IsProper a) he) hq
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@IsProper : MorphismProperty Scheme.{u}) e.hom (pullback.snd p u)).mp hq'

theorem actual_native_selected_vertical_proper
    {X Y : Scheme.{u}} (p : X ⟶ Y) (W : Y.Opens)
    (off : W.toScheme ⟶ X) (HO : IsPullback (𝟙 W.toScheme) off W.ι p)
    {ι : Type v} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (x : ∀ i, Fin 2 → A i) (hJ : ∀ i, Ideal.span (Set.range (x i)) = J i)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X)
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCov : W ⊔ (⨆ i, (u i).opensRange) = ⊤) : IsProper p := by
  classical
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Option ι)
      (fun i => match i with | none => W.toScheme | some j => Spec (A j))
      (fun i => match i with | none => W.ι | some j => u j)
      (by
        intro y
        have hy : y ∈ W ⊔ (⨆ i, (u i).opensRange) := hCov.symm ▸ Opens.mem_top y
        rcases Opens.mem_sup.mp hy with hw | hm
        · exact ⟨none,⟨y,hw⟩,rfl⟩
        · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hm
          obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
          exact ⟨some i,z,rfl⟩)
      (fun i => match i with | none => inferInstance | some j => inferInstanceAs (IsOpenImmersion (u j)))
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (f := p) 𝒰).mpr
  intro i
  change Option ι at i
  cases i with
  | none =>
    change IsProper (pullback.snd p W.ι)
    exact actual_cartesian_chart_projection_proper p (𝟙 W.toScheme) W.ι off HO inferInstance
  | some i =>
    change IsProper (pullback.snd p (u i))
    have hFG : (J i).FG := hJ i ▸ Submodule.fg_span (Set.finite_range (x i))
    have hq := second_rees_toSpecCoeff_isProper_of_fg (J i) hFG
    exact actual_cartesian_chart_projection_proper p (Proj.toSpecCoeff (grade (J i))) (u i) (l i) (H i) hq

end
end BiranII.NativeSelectedVerticalProper
