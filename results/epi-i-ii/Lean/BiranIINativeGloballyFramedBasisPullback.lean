import BiranIINativePulledSectionBasis
import BiranIIActualFramedSectionPullbackCoefficient

/-! A chosen section with coefficient one in an honest global frame
remains a basis after native pullback along any scheme arrow. -/
namespace BiranII.NativePulledSectionBasis
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open EPIPaperI.CriticalNativeUnitPullbackStructural
open BiranII.ActualFramedSectionPullbackCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_globally_framed_basis_pullback
    {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (e : M ≅ nativeUnit X)
    (U : X.Opens) (s : Γ(M,U)) (hs : e.hom.app U s = (1 : Γ(X,U))) :
    NativePulledSectionBasis f M U s := by
  let V := f ⁻¹ᵁ U
  let N := (pullback f).obj M
  let E : N ≅ nativeUnit Y := (pullback f).mapIso e ≪≫ nativePullbackUnitIso f
  let t : Γ(N,V) := actualNativePullSection f M U s
  have h : E.hom.app V t = (f.app U) (e.hom.app U s) :=
    actual_framed_section_pullback_reads_native_app f M e U s
  have he : E.hom.app V t = (1 : Γ(Y,V)) :=
    h.trans ((congrArg ((f.app U).hom) hs).trans (map_one _))
  have hO : NativeSectionBasis (nativeUnit Y) V (E.hom.app V t) := by
    change Function.Bijective (fun c : Γ(Y,V) => c • (E.hom.app V t))
    let oneV : Γ(nativeUnit Y,V) := (1 : Γ(Y,V))
    have hOne : E.hom.app V t = oneV := he
    rw [hOne]
    have hId : (fun c : Γ(Y,V) => c • oneV) =
        (fun c : Γ(Y,V) => (show Γ(nativeUnit Y,V) from c)) := by
      funext c
      change c * (1 : Γ(Y,V)) = c
      exact mul_one c
    rw [hId]
    exact (Function.bijective_id : Function.Bijective (id : Γ(Y,V) → Γ(Y,V)))
  exact (native_section_basis_map_iso_iff E V t).mp hO

end
end BiranII.NativePulledSectionBasis
