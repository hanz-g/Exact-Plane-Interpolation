import EPIPaperISexticOriginalCobleOldPunctureRegularPrincipal
import EPIPaperISexticOriginalCobleOriginalGammaCoframeAxisPuncture

/-! Specify the actual generator, not just some principal generator, on
an affine refinement of the old puncture inside the literal plane chart i.
For both binary-axis patches this uses the original homogeneous F/Y_i^6. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev P := (originalCobleOldPuncturedOpen K).toScheme
private abbrev j := originalCobleOldPuncturedLeg K
private abbrev k (i : Fin 3) := originalCoblePlaneChartSpecInclusion K i
private abbrev X (i : Fin 3) := OriginalCoblePlaneChartSpec K i
private abbrev G (T : Scheme.{u}) := Γ(T,⊤)

omit [CharZero K] [IsAlgClosed K] in
private def oldPlaneChartImage (i : Fin 3) {T : Scheme.{u}} [IsAffine T]
    (l : T ⟶ X K i) [IsOpenImmersion l] : (X K i).affineOpens :=
  ⟨l ''ᵁ (⊤ : T.Opens), (isAffineOpen_top T).image_of_isOpenImmersion l⟩

omit [CharZero K] [IsAlgClosed K] in
def originalCobleOldPuncturedPlaneSexticFrame (i : Fin 3) {T : Scheme.{u}} [IsAffine T]
    (l : T ⟶ X K i) [IsOpenImmersion l] : G T :=
  let A := oldPlaneChartImage K i l
  (l.appIso (⊤ : T.Opens)).hom
    ((X K i).presheaf.map (homOfLE (le_top : A.val ≤ ⊤)).op
      (originalCoblePlaneChartSexticGlobal K i))

theorem originalCobleOldPuncturedPlaneSexticFrame_regular_and_ideal (i : Fin 3)
    {T : Scheme.{u}} [IsAffine T] [Nonempty T]
    (c : T ⟶ P K) (l : T ⟶ X K i) [IsOpenImmersion l]
    (hc : c ≫ (j K ≫ originalCobleGluedOldProjection K) = l ≫ k K i) :
    let f := originalCobleOldPuncturedPlaneSexticFrame K i l
    IsRegular f ∧ ((originalCobleStrictTransformIdeal K).comap (c ≫ j K)).ideal
      ⟨⊤,isAffineOpen_top T⟩ = Ideal.span (Set.singleton f) := by
  let A := oldPlaneChartImage K i l
  let V : T.affineOpens := ⟨⊤,isAffineOpen_top T⟩
  let e : Γ(X K i,A.val) ≃+* G T := (l.appIso (⊤ : T.Opens)).commRingCatIsoToRingEquiv
  let u : Γ(X K i,A.val) :=
    (X K i).presheaf.map (homOfLE (le_top : A.val ≤ ⊤)).op
      (originalCoblePlaneChartSexticGlobal K i)
  obtain ⟨x⟩ := ‹Nonempty T›
  let _ : Nonempty A.val := ⟨⟨l x,⟨x,TopologicalSpace.Opens.mem_top x,rfl⟩⟩⟩
  let D := originalCobleStrictTransformIdeal K
  let F := (literalSexticOriginalQuotientToPlane K).ker
  let π := originalCobleGluedOldProjection K
  let L := F.comap (k K i)
  have hp : D.comap (c ≫ j K) = L.comap l := by
    calc
      _ = (D.comap (j K)).comap c := comap_comp D c (j K)
      _ = ((F.comap π).comap (j K)).comap c :=
        congrArg (fun I => I.comap c) (originalCobleStrictTransformIdeal_restrict_eq_pulled K)
      _ = (F.comap (j K ≫ π)).comap c :=
        congrArg (fun I => I.comap c) (comap_comp F (j K) π).symm
      _ = F.comap (c ≫ (j K ≫ π)) := (comap_comp F c (j K ≫ π)).symm
      _ = F.comap (l ≫ k K i) := congrArg (fun f => F.comap f) hc
      _ = L.comap l := comap_comp F l (k K i)
  obtain ⟨hreg,hL⟩ := originalCoblePlaneChartSextic_regular_principal_on_affine K i A
  change IsRegular (e u) ∧ (D.comap (c ≫ j K)).ideal V = Ideal.span (Set.singleton (e u))
  have hr : IsRegular (e u) := by
    constructor
    · intro a b h
      apply e.symm.injective
      exact hreg.left (by simpa only [map_mul,e.symm_apply_apply] using congrArg e.symm h)
    · intro a b h
      apply e.symm.injective
      exact hreg.right (by simpa only [map_mul,e.symm_apply_apply] using congrArg e.symm h)
  have hPull : (L.comap l).ideal V = (L.ideal A).comap e.symm.toRingHom :=
    ideal_comap_of_isOpenImmersion L l V
  have hSpan : (Ideal.span (Set.singleton u)).map e.toRingHom =
      Ideal.span (Set.singleton (e u)) :=
    (Ideal.map_span e.toRingHom (Set.singleton u)).trans (congrArg Ideal.span Set.image_singleton)
  exact ⟨hr,(congrArg (fun H : T.IdealSheafData => H.ideal V) hp).trans
    (hPull.trans ((Ideal.comap_symm e).trans ((congrArg (Ideal.map e.toRingHom) hL).trans hSpan)))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
