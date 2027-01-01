import BiranIINativeIsoGroundGlobalSections
import BiranIINativePullbackTopUnitNaturality

/-! Canonical global-section trace equivalence induced by the true
isomorphism of the same native line with an actual scheme pullback.
The inverse coefficient map is characterised exactly by the native
adjunction unit; this is the same construction used by the labelled
attaching target, separated here to avoid large dependent defeq. -/
namespace BiranII.NativePullbackTraceSectionsIso
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIsoGroundGlobalSections EPI.ActualNativePullbackSections
open BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativePullbackTraceSectionsIso
    (k : Type u) [CommRing k] {R P : Scheme.{u}}
    [R.Over (Spec (CommRingCat.of k))] [P.Over (Spec (CommRingCat.of k))]
    (w : R ≅ P) [w.hom.IsOver (Spec (CommRingCat.of k))]
    (T : P.Modules) {A : R.Modules} (e : A ≅ (pullback w.hom).obj T) :
    Γ(A,⊤) ≃ₗ[k] Γ(T,⊤) :=
  (nativeActualModuleIsoGroundSections k e).trans (nativeActualIsoPullbackGroundSections k w T).symm

theorem actual_native_pullback_trace_sections_iso_readback
    (k : Type u) [CommRing k] {R P : Scheme.{u}}
    [R.Over (Spec (CommRingCat.of k))] [P.Over (Spec (CommRingCat.of k))]
    (w : R ≅ P) [w.hom.IsOver (Spec (CommRingCat.of k))]
    (T : P.Modules) {A : R.Modules} (e : A ≅ (pullback w.hom).obj T)
    (s : Γ(A,⊤)) (t : Γ(T,⊤)) :
    nativePullbackTraceSectionsIso k w T e s = t ↔
      e.hom.app ⊤ s = actualNativePullSection w.hom T ⊤ t := by
  let E := nativeActualModuleIsoGroundSections k e
  let F := nativeActualIsoPullbackGroundSections k w T
  have hE : E s = e.hom.app ⊤ s := actual_native_module_iso_ground_sections_apply k e s
  have hF : F t = actualNativePullSection w.hom T ⊤ t :=
    actual_native_iso_pullback_ground_sections_apply k w T t
  change F.symm (E s) = t ↔ _
  constructor
  · intro h
    have hArg : E s = F t :=
      (F.apply_symm_apply (E s)).symm.trans (congrArg (fun x : Γ(T,⊤) => F x) h)
    exact hE.symm.trans (hArg.trans hF)
  · intro h
    apply F.injective
    exact (F.apply_symm_apply (E s)).trans (hE.trans (h.trans hF.symm))

theorem actual_native_pullback_trace_sections_iso_congr
    (k : Type u) [CommRing k] {R P : Scheme.{u}}
    [R.Over (Spec (CommRingCat.of k))] [P.Over (Spec (CommRingCat.of k))]
    (w w' : R ≅ P) [w.hom.IsOver (Spec (CommRingCat.of k))]
    [w'.hom.IsOver (Spec (CommRingCat.of k))]
    (h : w.hom = w'.hom)
    (T : P.Modules) {A : R.Modules} (e : A ≅ (pullback w.hom).obj T)
    (s : Γ(A,⊤)) :
    nativePullbackTraceSectionsIso k w' T (e ≪≫ (pullbackCongr h).app T) s =
      nativePullbackTraceSectionsIso k w T e s := by
  let t := nativePullbackTraceSectionsIso k w T e s
  have hE : e.hom.app ⊤ s = actualNativePullSection w.hom T ⊤ t :=
    (actual_native_pullback_trace_sections_iso_readback k w T e s t).1 rfl
  let C := (pullbackCongr h).app T
  have hC : C.hom.app ⊤ (actualNativePullSection w.hom T ⊤ t) =
      actualNativePullSection w'.hom T ⊤ t :=
    actual_native_pullback_top_unit_congr h T t
  have hNew : (e ≪≫ C).hom.app ⊤ s = actualNativePullSection w'.hom T ⊤ t :=
    (congrArg (fun y => C.hom.app ⊤ y) hE).trans hC
  exact (actual_native_pullback_trace_sections_iso_readback k w' T (e ≪≫ C) s t).2 hNew

end
end BiranII.NativePullbackTraceSectionsIso
