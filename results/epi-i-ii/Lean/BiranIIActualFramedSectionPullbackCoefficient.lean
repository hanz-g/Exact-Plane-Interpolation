import EPIPaperICriticalNativeUnitPullbackStructural

/-! Under one genuine common local frame, native pullback of the same
actual section has coefficient given by the actual structural app map.
This consumes the already checked native unit comparison. -/
namespace BiranII.ActualFramedSectionPullbackCoefficient
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_framed_section_pullback_reads_native_app
    {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (e : M ≅ nativeUnit X) (U : X.Opens) (s : Γ(M,U)) :
    let η := (pullbackPushforwardAdjunction f).unit
    let β := (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map e.hom)
    let γ := (Scheme.Modules.pushforward f).map (nativePullbackUnitIso f).hom
    (γ.app U).hom ((β.app U).hom ((η.app M).app U s)) =
      (f.app U).hom ((e.hom.app U).hom s) := by
  intro η β γ
  let O := nativeUnit X
  let G := (Scheme.Modules.pullback f) ⋙ (Scheme.Modules.pushforward f)
  have hNat : e.hom ≫ η.app O = η.app M ≫ β := η.naturality e.hom
  have hApply : (β.app U).hom ((η.app M).app U s) =
      (η.app O).app U ((e.hom.app U).hom s) :=
    (congrArg (fun j : M ⟶ G.obj O => (j.app U).hom s) hNat).symm
  exact (congrArg (γ.app U).hom hApply).trans
    (nativeUnit_pullback_app_structural f U ((e.hom.app U).hom s))

end
end BiranII.ActualFramedSectionPullbackCoefficient
