import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! Actual transport of universal quotient-section lifting along a
genuine scheme isomorphism, with the same pullback module and native
pushforward. This is ordinary exactness, not derived H¹ yet. -/
namespace BiranII.NativeIsoUniversalQuotientLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def NativeUniversalQuotientLift {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ {N Q : X.Modules} (f : M ⟶ N) (g : N ⟶ Q) (hfg : f ≫ g = 0),
    (ShortComplex.mk f g hfg).ShortExact → Function.Surjective (g.app ⊤)

def nativeActualIsoPushforwardEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pushforward e.hom) (pushforward e.inv)
    ((pushforwardComp e.hom e.inv ≪≫ pushforwardCongr e.hom_inv_id ≪≫ pushforwardId X).symm)
    (pushforwardComp e.inv e.hom ≪≫ pushforwardCongr e.inv_hom_id ≪≫ pushforwardId Y)

theorem actual_native_iso_pushforward_shortExact
    {X Y : Scheme.{u}} (e : X ≅ Y) (C : ShortComplex X.Modules) (hC : C.ShortExact) :
    (C.map (pushforward e.hom)).ShortExact := by
  let E := nativeActualIsoPushforwardEquivalence e
  let _ : (pushforward e.hom).IsEquivalence := by
    change E.functor.IsEquivalence
    exact E.isEquivalence_functor
  exact hC.map_of_exact (pushforward e.hom)

def nativeActualIsoPushPullUnit {X Y : Scheme.{u}} (e : X ≅ Y) (T : Y.Modules) :
    T ≅ (pushforward e.hom).obj ((Scheme.Modules.pullback e.hom).obj T) := by
  let E := nativeActualIsoPushforwardEquivalence e
  let _ : (pushforward e.hom).IsEquivalence := by
    change E.functor.IsEquivalence
    exact E.isEquivalence_functor
  exact asIso ((pullbackPushforwardAdjunction e.hom).unit.app T)

theorem actual_native_universal_quotient_lift_of_iso_pushforward
    {X Y : Scheme.{u}} (e : X ≅ Y) (M : X.Modules) (T : Y.Modules)
    (eM : (pushforward e.hom).obj M ≅ T) (hT : NativeUniversalQuotientLift T) :
    NativeUniversalQuotientLift M := by
  intro N Q f g hfg hC
  let C := ShortComplex.mk f g hfg
  let F := pushforward e.hom
  let P := C.map F
  have hP : P.ShortExact := actual_native_iso_pushforward_shortExact e C hC
  let f' := eM.inv ≫ P.f
  have hfg' : f' ≫ P.g = 0 := by simp only [f',Category.assoc,P.zero,comp_zero]
  let C' := ShortComplex.mk f' P.g hfg'
  let a : P ≅ C' :=
    ShortComplex.isoMk eM (Iso.refl _) (Iso.refl _)
      (by
        change eM.hom ≫ (eM.inv ≫ P.f) = P.f ≫ 𝟙 _
        rw [Iso.hom_inv_id_assoc,Category.comp_id])
      (by simp only [C',Iso.refl_hom,Category.id_comp,Category.comp_id])
  have hC' : C'.ShortExact := ShortComplex.shortExact_of_iso a hP
  have hSur : Function.Surjective (P.g.app ⊤) := hT f' P.g hfg' hC'
  exact hSur

theorem actual_native_universal_quotient_lift_of_iso_pullback
    {X Y : Scheme.{u}} (e : X ≅ Y) (M : X.Modules) (T : Y.Modules)
    (eM : M ≅ (Scheme.Modules.pullback e.hom).obj T) (hT : NativeUniversalQuotientLift T) :
    NativeUniversalQuotientLift M :=
  actual_native_universal_quotient_lift_of_iso_pushforward e M T
    (((pushforward e.hom).mapIso eM) ≪≫ (nativeActualIsoPushPullUnit e T).symm) hT

end
end BiranII.NativeIsoUniversalQuotientLift
