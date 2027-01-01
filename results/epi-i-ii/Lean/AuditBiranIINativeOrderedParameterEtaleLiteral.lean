import BiranIINativeOrderedParameterEtale

namespace BiranII.NativeOrderedParameterEtale.Literal
open AlgebraicGeometry CategoryTheory
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual finite ordered map is induced by the actual native
coproduct hom with the given factor coordinate maps. Its projection
equations and its true étaleness are literal. -/
theorem literal_actual_native_ordered_parameter_alg_map_etale
    {k : Type u} [CommRing k] {n : ℕ}
    (A B : Fin n → CommAlgCat.{u} k) (c : ∀ i, B i →ₐ[k] A i)
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (c i).toRingHom))) :
    let D := orderedParameterPoint B (fun i => (orderedParameterInclusion A i).comp (c i))
    let F : orderedParameterScheme A ⟶ orderedParameterScheme B :=
      Spec.map (CommRingCat.ofHom D.toRingHom)
    Etale F ∧ F ≫ orderedParameterGround B = orderedParameterGround A ∧
      ∀ i, F ≫ orderedParameterProjection B i =
        orderedParameterProjection A i ≫ Spec.map (CommRingCat.ofHom (c i).toRingHom) := by
  intro D F
  let gA := CommRingCat.ofHom (algebraMap k (orderedParameterRing A))
  let gB := CommRingCat.ofHom (algebraMap k (orderedParameterRing B))
  let d := CommRingCat.ofHom D.toRingHom
  have hG' : gB ≫ d = gA := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact D.commutes x
  have hG : F ≫ orderedParameterGround B = orderedParameterGround A :=
    (Spec.map_comp gB d).symm.trans (congrArg (fun h => Spec.map h) hG')
  have hP (i : Fin n) : F ≫ orderedParameterProjection B i =
      orderedParameterProjection A i ≫ Spec.map (CommRingCat.ofHom (c i).toRingHom) := by
    let a := CommRingCat.ofHom (orderedParameterInclusion A i).toRingHom
    let b := CommRingCat.ofHom (orderedParameterInclusion B i).toRingHom
    let r := CommRingCat.ofHom (c i).toRingHom
    have h : b ≫ d = r ≫ a := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact orderedParameterPoint_inclusion B
        (fun j => (orderedParameterInclusion A j).comp (c j)) i x
    exact (Spec.map_comp b d).symm.trans
      ((congrArg (fun z => Spec.map z) h).trans (Spec.map_comp r a))
  have hf (i : Fin n) :
      Spec.map (CommRingCat.ofHom (c i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (B i))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (A i))) := by
    let a := CommRingCat.ofHom (algebraMap k (A i))
    let b := CommRingCat.ofHom (algebraMap k (B i))
    let r := CommRingCat.ofHom (c i).toRingHom
    have h : b ≫ r = a := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (c i).commutes x
    exact (Spec.map_comp b r).symm.trans (congrArg (fun z => Spec.map z) h)
  exact ⟨actual_native_ordered_parameter_map_etale A B
    (fun i => Spec.map (CommRingCat.ofHom (c i).toRingHom)) hf hEta F hG hP,hG,hP⟩

end
end BiranII.NativeOrderedParameterEtale.Literal
