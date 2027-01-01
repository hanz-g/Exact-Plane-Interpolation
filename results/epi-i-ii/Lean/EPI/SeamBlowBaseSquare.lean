import EPI.SeamBlowBaseComparison

/-! A relative effective Cartier exceptional divisor suffices for the base change square, over any base scheme. -/
namespace EPI.Incidence.Coble.BlowBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.PlaneBase
variable {X T Y B : Scheme.{u}} (I : X.IdealSheafData) (g : Y ⟶ X)
theorem blowup_square (h : CartierAfter I g) :
    IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase := by
  have := comparison I g h
  exact IsPullback.of_iso_pullback ⟨(I.blowupMap_blowupToBase g).symm⟩
    (asIso (I.blowupBaseChangeHom g)) (I.blowupBaseChangeHom_fst g)
      (I.blowupBaseChangeHom_snd g)

theorem specified (h : CartierAfter I g) {J : Y.IdealSheafData} (e : J = I.comap g) :
    IsPullback J.blowupToBase (I.blowupMapOfEq e) g I.blowupToBase := by
  subst J
  rw [blowupMapOfEq_rfl]
  exact blowup_square I g h

variable {k : Y ⟶ T} {f : X ⟶ B} {s : T ⟶ B}

theorem preserved (p : IsPullback g k f s)
    (r : (I.comap I.blowupToBase).IsRelativeEffectiveCartier (I.blowupToBase ≫ f)) :
    CartierAfter I g := by
  have sq := (IsPullback.of_hasPullback g I.blowupToBase).flip.paste_vert p
  have b := (r.comap_of_isPullback sq).isEffectiveCartier
  rw [← comap_comp,← pullback.condition,comap_comp] at b
  exact b

theorem relative_square (p : IsPullback g k f s)
    (r : (I.comap I.blowupToBase).IsRelativeEffectiveCartier (I.blowupToBase ≫ f))
    {J : Y.IdealSheafData} (e : J = I.comap g) :
    IsPullback (I.blowupMapOfEq e) (J.blowupToBase ≫ k) (I.blowupToBase ≫ f) s :=
  (specified I g (preserved I g p r) e).flip.paste_vert p

end
end EPI.Incidence.Coble.BlowBase
