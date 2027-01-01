import BiranIINativeCountableIndependentDrift
import BiranIIQuadraticArcAlgebraicIndependence

/-! Having enlarged the actual chosen coefficient field so that every
selected original direction value belongs to it, choose independent
quadratic drift for exactly the same finite roster, not a reindexed
geometric family. The field is not subsequently enlarged. The generic
quadratic coordinate values are independent over that very field. -/
namespace BiranII.NativeActualDirectionFieldDrift
set_option autoImplicit false
noncomputable section
universe u w v

theorem actual_native_choose_direction_field_drift
    (K : Type u) [Field K] [IsAlgClosed K] [Uncountable K]
    (k₁ : Subfield K) [Countable k₁]
    (ι : Type w) (Marks : ι → Type v) [Finite (Σ i, Marks i)]
    (dir : (Σ i, Marks i) → Fin 2 → K) (dir₁ : (Σ i, Marks i) → Fin 2 → k₁)
    (hDirVal : ∀ x j, (dir₁ x j : K) = dir x j) :
    ∃ drift : (Σ i, Marks i) → Fin 2 → K,
      AlgebraicIndependent k₁ (fun x : (Σ i, Marks i) × Fin 2 => drift x.1 x.2) ∧
      ∀ (F : Type u) [Field F] [Algebra K F],
        let _ : Algebra k₁ F := ((algebraMap K F).comp k₁.subtype).toAlgebra
        ∀ (t : F), Transcendental K t →
        AlgebraicIndependent k₁ (fun x : (Σ i, Marks i) × Fin 2 =>
          t * algebraMap K F (dir x.1 x.2) + t^2 * algebraMap K F (drift x.1 x.2)) := by
  classical
  let J := (Σ i, Marks i)
  let _ : Fintype J := Fintype.ofFinite J
  let E : J ≃ ULift.{u} (Fin (Fintype.card J)) :=
    (Fintype.equivFin J).trans Equiv.ulift.symm
  obtain ⟨b,hb⟩ := BiranII.NativeCountableIndependentDrift.actual_labelled_plane_independent_drift
    k₁ K (ULift.{u} (Fin (Fintype.card J)))
  let f : J × Fin 2 → ULift.{u} (Fin (Fintype.card J)) × Fin 2 := fun x => (E x.1,x.2)
  have hf : Function.Injective f := by
    intro x y h
    have h₁ : E x.1 = E y.1 :=
      congrArg (fun z : ULift.{u} (Fin (Fintype.card J)) × Fin 2 => z.1) h
    have h₂ : x.2 = y.2 :=
      congrArg (fun z : ULift.{u} (Fin (Fintype.card J)) × Fin 2 => z.2) h
    exact Prod.ext (E.injective h₁) h₂
  let drift (x : J) (j : Fin 2) : K := b (f (x,j))
  have hAI : AlgebraicIndependent k₁ (fun x : J × Fin 2 => drift x.1 x.2) := hb.comp f hf
  refine ⟨drift,hAI,?_⟩
  intro F hF hKF
  let _ : Field F := hF
  let _ : Algebra K F := hKF
  let algK : Algebra k₁ K := inferInstance
  let algF : Algebra k₁ F := ((algebraMap K F).comp k₁.subtype).toAlgebra
  let _ : Algebra k₁ K := algK
  let _ : Algebra k₁ F := algF
  let _ : SMul k₁ K := algK.toSMul
  let _ : SMul K F := hKF.toSMul
  let _ : SMul k₁ F := algF.toSMul
  have hTower : @IsScalarTower k₁ K F algK.toSMul hKF.toSMul algF.toSMul :=
    @IsScalarTower.of_algebraMap_eq' k₁ K F _ _ _ algK hKF algF
      (RingHom.ext fun _ => rfl)
  let _ : IsScalarTower k₁ K F := hTower
  change ∀ (t : F), Transcendental K t →
    AlgebraicIndependent k₁ (fun x : J × Fin 2 =>
      t * algebraMap K F (dir x.1 x.2) + t^2 * algebraMap K F (drift x.1 x.2))
  intro t ht
  have hGen := BiranII.QuadraticArcAlgebraicIndependence.quadratic_arc_coordinates_algebraicIndependent
    (k₀ := ↥k₁) (k := K) (F := F)
    (fun x : J × Fin 2 => dir₁ x.1 x.2) (fun x : J × Fin 2 => drift x.1 x.2) t hAI ht
  have hRead (x : J × Fin 2) : algebraMap k₁ F (dir₁ x.1 x.2) =
      algebraMap K F (dir x.1 x.2) :=
    show algebraMap K F (dir₁ x.1 x.2 : K) = algebraMap K F (dir x.1 x.2) from
      congrArg (algebraMap K F) (hDirVal x.1 x.2)
  have hEq : (fun x : J × Fin 2 =>
      t * algebraMap k₁ F (dir₁ x.1 x.2) + t^2 * algebraMap K F (drift x.1 x.2)) =
      (fun x : J × Fin 2 =>
      t * algebraMap K F (dir x.1 x.2) + t^2 * algebraMap K F (drift x.1 x.2)) := by
    funext x
    rw [hRead x]
  exact hEq ▸ hGen

end
end BiranII.NativeActualDirectionFieldDrift
