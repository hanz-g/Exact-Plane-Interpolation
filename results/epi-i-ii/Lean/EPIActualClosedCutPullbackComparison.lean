import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeCutScheme

/-! Native closed-cut comparison with actual pullback. Reuses the
strict original degree-one central chart argument for the ONE given
closed immersion and ONE given affine quotient. -/
noncomputable section
namespace EPI.ActualClosedCutPullbackComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {T X Y Z : Scheme.{u}}
variable (a : X⟶Y) (c : Z⟶Y) [IsClosedImmersion c]
variable (q : T⟶X) [IsClosedImmersion q]
variable (h : q.ker=c.ker.comap a)

def actualClosedCutToSubscheme : T⟶Z := by
  let p := pullback.fst a c
  let _ : IsClosedImmersion p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback a c).flip (inferInstance : IsClosedImmersion c)
  have hk : p.ker=q.ker := (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion c a).trans h.symm
  exact IsClosedImmersion.lift p q hk.le≫pullback.snd a c

theorem actual_closed_cut_cartesian :
    IsPullback q (actualClosedCutToSubscheme a c q h) a c := by
  let p := pullback.fst a c
  let _ : IsClosedImmersion p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback a c).flip (inferInstance : IsClosedImmersion c)
  have hk : p.ker=q.ker := (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion c a).trans h.symm
  let l := IsClosedImmersion.lift p q hk.le
  let _ : IsIso l := IsClosedImmersion.isIso_lift p q hk
  have H : IsPullback q l (𝟙 _) p := IsPullback.of_vert_isIso
    ⟨(Category.comp_id q).trans (IsClosedImmersion.lift_fac p q hk.le).symm⟩
  change IsPullback q (l≫pullback.snd a c) a c
  simpa only [Category.id_comp] using H.paste_vert (IsPullback.of_hasPullback a c)

theorem actual_closed_cut_to_subscheme_open [IsOpenImmersion a] :
    IsOpenImmersion (actualClosedCutToSubscheme a c q h) :=
  MorphismProperty.of_isPullback (actual_closed_cut_cartesian a c q h) (inferInstance : IsOpenImmersion a)

end EPI.ActualClosedCutPullbackComparison
