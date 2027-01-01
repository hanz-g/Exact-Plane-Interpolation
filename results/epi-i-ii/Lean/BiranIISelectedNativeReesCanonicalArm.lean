import BiranIISelectedNativeReesOnPhysicalArm
import BiranIINativeFlatReesCanonicalProjection

/-! Pull the same given vertical marked chart through the actual chosen field.
The two target pullbacks are the chosen scalar fibres of the supplied schemes;
the source is Proj of the extension of the same old chart ideal. -/
namespace BiranII.SelectedNativeReesCanonicalArm
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open reesAlgebra
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

open BiranII.NativeFlatReesCanonicalProjection
open BiranII.SecondReesPhysicalCutCube

theorem actual_selected_scalar_canonical_rees_on_physical_arm
    {K k B : Type u} [CommRing K] [Field k] [CommRing B]
    [Algebra K k] [Algebra K B] [Module.Flat K k]
    {X Y : Scheme.{u}} (b : X ⟶ Y) (s : Y ⟶ Spec (CommRingCat.of K))
    (J : Ideal B) (j : Spec (CommRingCat.of B) ⟶ Y) (hj : IsOpenImmersion j)
    (l : Proj (grade J) ⟶ X) (hl : IsOpenImmersion l)
    (H : IsPullback (Proj.toSpecCoeff (grade J)) l j b)
    (hK : j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K B))) :
    let T := B ⊗[K] k
    let JT := J.map (algebraMap B T)
    let a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K k))
    let q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B T))
    let y := pullback.fst s a
    let x := pullback.fst (b ≫ s) a
    ∃ b' : pullback (b ≫ s) a ⟶ pullback s a,
    ∃ j' : Spec (CommRingCat.of T) ⟶ pullback s a,
    ∃ l' : Proj (grade JT) ⟶ pullback (b ≫ s) a,
    let f : Proj (grade JT) ⟶ Proj (grade J) :=
      Proj.map (nativeFlatReesScalarGradedMap (S := T) J)
        (nativeFlatReesScalarGradedIrrelevant (S := T) J)
    IsPullback x b' b y ∧ IsPullback q j' j y ∧
      IsPullback f (Proj.toSpecCoeff (grade JT)) (Proj.toSpecCoeff (grade J)) q ∧
      IsPullback f l' l x ∧ IsPullback (Proj.toSpecCoeff (grade JT)) l' j' b' ∧
      IsOpenImmersion j' ∧ IsOpenImmersion l' := by
  intro T JT a q y x
  let ck : CommRingCat.of k ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : k →+* T)
  let cB : CommRingCat.of B ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap B T)
  have HA : IsPullback q (Spec.map ck) (j ≫ s) a := by
    rw [hK]
    exact isPullback_SpecMap_of_isPushout
      (CommRingCat.ofHom (algebraMap K B)) (CommRingCat.ofHom (algebraMap K k))
      cB ck (CommRingCat.isPushout_tensorProduct K B k)
  have HY := IsPullback.of_hasPullback s a
  let j' : Spec (CommRingCat.of T) ⟶ pullback s a :=
    HY.lift (q ≫ j) (Spec.map ck) (by rw [Category.assoc, HA.w])
  have HJ : IsPullback q j' j y := HA.of_bot' HY
  have HX := IsPullback.of_hasPullback (b ≫ s) a
  let b' : pullback (b ≫ s) a ⟶ pullback s a :=
    HY.lift (x ≫ b) (pullback.snd (b ≫ s) a) (by rw [Category.assoc, HX.w])
  have HB : IsPullback x b' b y := HX.of_bot' HY
  let _ : Module.Flat B T := Module.Flat.baseChange K B k
  have HJrees := actual_native_flat_rees_canonical_projection_cartesian (S := T) J
  obtain ⟨l', _, _, HXrees, HYrees⟩ :=
    physical_cut_chart_cube _ _ _ q l j b j' y x b' HJrees H HJ.flip HB
  exact ⟨b', j', l', HB, HJ, HJrees, HXrees, HYrees,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HJ hj,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HXrees hl⟩

end
end BiranII.SelectedNativeReesCanonicalArm
