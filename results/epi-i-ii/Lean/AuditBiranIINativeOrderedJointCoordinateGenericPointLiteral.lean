import BiranIINativeOrderedJointCoordinateGenericPoint
import BiranIINativeOrderedDistinctConfiguration

namespace BiranII.NativeOrderedJointCoordinateGenericPoint.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeOrderedJointAxisPolynomial BiranII.NativeOrderedSchemePower
open BiranII.NativeOrderedDistinctConfiguration
set_option autoImplicit false
noncomputable section
universe u w v

/-- On the original finite cluster labels, the actual field marks with
independent chosen model coordinates determine a generic point of the
same native ordered configuration. An ordering only reads the actual
labels; the actual point projections and distinctness are literal. -/
theorem literal_actual_native_original_labelled_generic_configuration
    (k F : Type u) [Field k] [Field F] [Algebra k F]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (.of k)) [GeometricallyIntegral π]
    [LocallyOfFiniteType π] [IsSeparated π]
    (ι : Type w) (Marks : ι → Type v) (n : ℕ) (e : Fin n ≃ (Σ i, Marks i))
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (c : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (c i).toRingHom)))
    (m : (Σ i, Marks i) → (Spec (.of F) ⟶ Y))
    (Q : ∀ a : Σ i, Marks i, A a.1 →ₐ[k] F)
    (hRead : ∀ a, m a = Spec.map (CommRingCat.ofHom (Q a).toRingHom) ≫ v a.1)
    (hDistinct : Function.Injective m)
    (hAI : AlgebraicIndependent k (fun a : (Σ i, Marks i) × Fin 2 =>
      Q a.1 (c a.1.1 (MvPolynomial.X a.2)))) :
    ∃ q : Spec (.of F) ⟶ orderedPower π n,
      q ≫ orderedGround π n = Spec.map (CommRingCat.ofHom (algebraMap k F)) ∧
      (∀ i, q ≫ orderedProjection π n i = m (e i)) ∧
      q (genericPoint (Spec (.of F))) = (by
        let _ : IsIntegral (orderedPower π n) :=
          EPI.NativeOrderedCountableConfiguration.actual_orderedPower_integral k π n
        exact genericPoint (orderedPower π n)) ∧
      q (genericPoint (Spec (.of F))) ∈ orderedDistinctOpen π n := by
  let A' (i : Fin n) := A (e i).1
  let v' (i : Fin n) : Spec (CommRingCat.of (A' i)) ⟶ Y := v (e i).1
  let _ : ∀ i, IsOpenImmersion (v' i) := fun i => inferInstanceAs (IsOpenImmersion (v (e i).1))
  let f (a : OrderedJointAxis.{u} n) : (Σ i, Marks i) × Fin 2 := (e a.1.down,a.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨i⟩,j⟩ ⟨⟨i'⟩,j'⟩ h
    have hi : i = i' := e.injective
      (congrArg (fun z : (Σ i, Marks i) × Fin 2 => z.1) h)
    have hj : j = j' := congrArg (fun z : (Σ i, Marks i) × Fin 2 => z.2) h
    cases hi
    cases hj
    rfl
  have hAI' : AlgebraicIndependent k (fun a : OrderedJointAxis.{u} n =>
      Q (e a.1.down) (c (e a.1.down).1 (MvPolynomial.X a.2))) := hAI.comp f hf
  obtain ⟨q,hG,hP,hGen⟩ :=
    actual_native_ordered_independent_joint_coordinate_generic_point k F π n A' v'
      (fun i => hv (e i).1) (fun i => c (e i).1) (fun i => hEta (e i).1)
      (fun i => Q (e i)) hAI'
  have hP' (i : Fin n) : q ≫ orderedProjection π n i = m (e i) :=
    (hP i).trans (hRead (e i)).symm
  have hDisj : Function.Injective (fun i => q ≫ orderedProjection π n i) := by
    intro i j hij
    apply e.injective
    apply hDistinct
    exact (hP' i).symm.trans (hij.trans (hP' j))
  exact ⟨q,hG,hP',hGen,(actual_field_point_in_configuration_iff π n q _).2 hDisj⟩

end
end BiranII.NativeOrderedJointCoordinateGenericPoint.Literal
