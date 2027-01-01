import BiranIILiteralOpenTensorRestriction
import BiranIINativePullbackTrivialOnFrame

/-! An arbitrary actual arrow may lie in the preimage of one fixed
outer projective frame, even if it is not an open immersion. Collapse the
three factors on that literal open, then pull the resulting native
isomorphism back. This applies after scalar specialization without assuming
that the chosen residue morphism is open or an abstract tensor comparison. -/
namespace BiranII.NativeThreeFactorFramedImage
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.LiteralOpenTensorRestriction BiranII.NativePullbackTrivialOnFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_three_factor_framed_image
    {X Y S P : Scheme.{u}} (j : X ⟶ Y)
    (d : Y ⟶ S) (v : Y ⟶ P) (Q : P.Opens)
    (hQ : Set.range (j ≫ v) ⊆ Set.range Q.ι)
    (D₀ : S.Modules) (H L : Y.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (eT : SheafOfModules.unit Q.toScheme.ringCatSheaf ≅ T.restrict Q.ι)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf ((pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y.sheaf H ((pullback v).obj T))) :
    Nonempty ((pullback j).obj L ≅ (pullback j).obj H) := by
  let U := v ⁻¹ᵁ Q
  have h : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    have hz : (j ≫ v) z ∈ Set.range Q.ι := hQ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι] at hz ⊢
    exact hz
  let jU := IsOpenImmersion.lift U.ι j h
  have hjU : jU ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hV : Set.range (U.ι ≫ v) ⊆ Set.range Q.ι := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.property
  let D : Y.Modules := (pullback d).obj D₀
  let V : Y.Modules := (pullback v).obj T
  let eD : D.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (restrictFunctorIsoPullback U.ι).app D ≪≫ (pullbackComp U.ι d).app D₀ ≪≫
      (pullback (U.ι ≫ d)).mapIso e₀ ≪≫ nativePullbackUnitIso (U.ι ≫ d)
  let eV : V.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (restrictFunctorIsoPullback U.ι).app V ≪≫ (pullbackComp U.ι v).app T ≪≫
      actual_native_pullback_trivial_on_frame (U.ι ≫ v) Q hV T eT
  let R := restrictFunctor U.ι
  let A : Y.Modules := TauCeti.SheafOfModules.tensorProduct Y.sheaf H V
  let B : Y.Modules := TauCeti.SheafOfModules.tensorProduct Y.sheaf D A
  let E (N : Y.Modules) : (pullback j).obj N ≅ (pullback jU).obj (R.obj N) :=
    (pullbackCongr hjU.symm).app N ≪≫ ((pullbackComp jU U.ι).app N).symm ≪≫
      (pullback jU).mapIso ((restrictFunctorIsoPullback U.ι).app N).symm
  let eA : R.obj A ≅ R.obj H :=
    actualLiteralOpenRestrictTensorIso U H V ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight U.toScheme.sheaf (M := R.obj H) eV ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoRight U.toScheme.sheaf (R.obj H)
  let eB : R.obj B ≅ R.obj H :=
    actualLiteralOpenRestrictTensorIso U D A ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft U.toScheme.sheaf (N := R.obj A) eD ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft U.toScheme.sheaf (R.obj A) ≪≫ eA
  exact ⟨(pullback j).mapIso eL ≪≫ E B ≪≫ (pullback jU).mapIso eB ≪≫ (E H).symm⟩

end
end BiranII.NativeThreeFactorFramedImage
