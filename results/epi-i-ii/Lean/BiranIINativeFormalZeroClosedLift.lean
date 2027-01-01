import BiranIINativeFormalClosedVerticalMarkedRoster

/-! Actual formal pullback of a closed subscheme lying over the
literal parameter-zero point. The source scheme is unchanged
because the residue parameter square is the genuine Cartesian one.
This is the exact arrow used for the original E_i on T_R. -/
namespace BiranII.NativeFormalZeroClosedLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeFormalClosedVerticalMarkedRoster BiranII.OriginalPointedCoordinateGraph
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_formal_zero_closed_lift (k : Type u) [Field k]
    {T Z B : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of (Polynomial k)))
    (pZ : T ⟶ Z) (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (H : IsPullback pZ rT q
      (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X))))
    (j : B ⟶ Z) [IsClosedImmersion j] (r : B ⟶ Spec (CommRingCat.of k))
    (hjτ : j ≫ q = r ≫ parameterZero (k := k)) :
    ∃ jF : B ⟶ T,
      jF ≫ pZ = j ∧
      jF ≫ rT = r ≫ Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ∧
      IsPullback (𝟙 B) jF j pZ ∧ IsClosedImmersion jF ∧ jF.ker = j.ker.comap pZ := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k))
  let z₀ := parameterZero (k := k)
  let τ := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X))
  have Hzero : IsPullback (𝟙 (Spec (CommRingCat.of k))) c z₀ τ :=
    (actual_native_formal_residue_parameter_cartesian k).flip
  have hzc : z₀ = c ≫ τ := (Category.id_comp _).symm.trans Hzero.w
  have hjc : j ≫ q = (r ≫ c) ≫ τ :=
    hjτ.trans ((congrArg (r ≫ ·) hzc).trans (Category.assoc _ _ _).symm)
  let jF : B ⟶ T := H.lift j (r ≫ c) hjc
  have hF₁ : jF ≫ pZ = j := H.lift_fst _ _ _
  have hF₂ : jF ≫ rT = r ≫ c := H.lift_snd _ _ _
  have Hid : IsPullback (𝟙 B) r r (𝟙 (Spec (CommRingCat.of k))) := IsPullback.of_id_fst
  have Hout := Hid.paste_vert Hzero
  rw [← hF₂,← hjτ] at Hout
  have HF : IsPullback (𝟙 B) jF j pZ := Hout.of_bot
    (by rw [Category.id_comp,hF₁]) H
  let _ : IsClosedImmersion jF := MorphismProperty.of_isPullback (P := @IsClosedImmersion) HF inferInstance
  let e := HF.flip.isoPullback
  let f := pullback.fst pZ j
  have hRead : e.hom ≫ f = jF := HF.flip.isoPullback_hom_fst
  have hK : jF.ker = j.ker.comap pZ :=
    (congrArg Scheme.Hom.ker hRead.symm).trans
      ((Scheme.Hom.ker_comp_of_isIso e.hom f).trans
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j pZ))
  exact ⟨jF,hF₁,hF₂,HF,inferInstance,hK⟩

end
end BiranII.NativeFormalZeroClosedLift
