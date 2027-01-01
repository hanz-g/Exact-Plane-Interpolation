import BiranIINativeFlatPulledAffineChart
import BiranIINativeFlatReesCanonicalProjection
import BiranIISecondReesPhysicalCutCube

/-! The same actual original marked Rees diagram after flat affine
pullback, with the literal canonical graded map on each chart and
the genuine off-support identity.  Both maps into the actual
pullback scheme are retained. -/
namespace BiranII.NativeFlatPulledReesCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeFlatPulledAffineChart
open BiranII.NativeFlatReesCanonicalProjection BiranII.SecondReesPhysicalCutCube
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_flat_pulled_rees_marked_chart
    {T Y G : Scheme.{u}} (f : T ⟶ Y) (b : G ⟶ Y)
    (D : Y.IdealSheafData) (U : Y.affineOpens)
    (Q : FlatPulledAffineChart f U)
    (l : Proj (grade (D.ideal U)) ⟶ G)
    (H : IsPullback (Proj.toSpecCoeff (grade (D.ideal U))) l U.property.fromSpec b) :
    let B : Type u := Γ(Y,U.val)
    let C : Type u := Γ(T,Q.V.val)
    let J : Ideal B := D.ideal U
    let _ : Algebra B C := Q.coeff.hom.toAlgebra
    let _ : Module.Flat B C := Q.coeffFlat
    let K : Ideal C := J.map Q.coeff.hom
    let a : Proj (grade K) ⟶ Proj (grade J) :=
      Proj.map (nativeFlatReesScalarGradedMap (S := C) J)
        (nativeFlatReesScalarGradedIrrelevant (S := C) J)
    ∃ m : Proj (grade K) ⟶ pullback b f,
      m ≫ pullback.fst b f = a ≫ l ∧
      m ≫ pullback.snd b f = Proj.toSpecCoeff (grade K) ≫ Q.V.property.fromSpec ∧
      IsPullback (Proj.toSpecCoeff (grade K)) m Q.V.property.fromSpec (pullback.snd b f) := by
  intro B C J overBC flatBC K a
  let _ : Algebra B C := overBC
  let _ : Module.Flat B C := flatBC
  let p := Proj.toSpecCoeff (grade J)
  let p' := Proj.toSpecCoeff (grade K)
  have HA : IsPullback a p' p (Spec.map Q.coeff) :=
    actual_native_flat_rees_canonical_projection_cartesian (S := C) J
  obtain ⟨m,hm₁,hm₂,_hm,hmCart⟩ := physical_cut_chart_cube
    a p' p (Spec.map Q.coeff) l U.property.fromSpec b Q.V.property.fromSpec f
    (pullback.fst b f) (pullback.snd b f) HA H Q.cartesian (IsPullback.of_hasPullback b f)
  exact ⟨m,hm₁,hm₂,hmCart⟩

theorem actual_native_pulled_rees_off_chart
    {T Y G : Scheme.{u}} (f : T ⟶ Y) (b : G ⟶ Y)
    (W : Y.Opens) (off : W.toScheme ⟶ G)
    (H : IsPullback (𝟙 W.toScheme) off W.ι b) :
    let W' := f ⁻¹ᵁ W
    ∃ off' : W'.toScheme ⟶ pullback b f,
      off' ≫ pullback.fst b f = (f ∣_ W) ≫ off ∧
      off' ≫ pullback.snd b f = W'.ι ∧
      IsPullback (𝟙 W'.toScheme) off' W'.ι (pullback.snd b f) := by
  intro W'
  have HL : IsPullback (f ∣_ W) (𝟙 W'.toScheme) (𝟙 W.toScheme) (f ∣_ W) :=
    IsPullback.of_id_snd
  obtain ⟨off',h₁,h₂,_h,hCart⟩ := physical_cut_chart_cube
    (f ∣_ W) (𝟙 W'.toScheme) (𝟙 W.toScheme) (f ∣_ W) off W.ι b W'.ι f
    (pullback.fst b f) (pullback.snd b f) HL H (isPullback_morphismRestrict f W).flip
    (IsPullback.of_hasPullback b f)
  exact ⟨off',h₁,(h₂.trans (Category.id_comp _)),hCart⟩
end
end BiranII.NativeFlatPulledReesCharts
