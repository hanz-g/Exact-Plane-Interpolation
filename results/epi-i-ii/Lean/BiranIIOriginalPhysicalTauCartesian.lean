import BiranIIOriginalPhysicalTauParameter
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Universal property of the literal physical first τ-chart quotient.
The four ring arrows already used by the original parameter square stay
fixed. No auxiliary affine presentation is introduced. -/
namespace BiranII.OriginalPhysicalTauCartesian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalPhysicalTauParameter

set_option autoImplicit false

noncomputable section
universe u
variable {R : Type u} [CommRing R] (τ : R) (hτ : τ ≠ 0)

theorem original_physical_tau_ring_pushout :
    IsPushout
      (CommRingCat.ofHom (originalActualTauParameterCoeff τ hτ))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))))
      (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ)))
      (CommRingCat.ofHom (originalPhysicalTauResidueCoeff τ hτ)) := by
  let Q := CommRingCat.of (firstDNCActualTauChart τ hτ)
  let C := CommRingCat.of (tauClosedRing τ hτ)
  let φ : CommRingCat.of R ⟶ Q := CommRingCat.ofHom (originalActualTauParameterCoeff τ hτ)
  let μ := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))
  let k : Q ⟶ C := CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ))
  let β := CommRingCat.ofHom (originalPhysicalTauResidueCoeff τ hτ)
  have hw : φ ≫ k = μ ≫ β :=
    CommRingCat.hom_ext (original_physical_tau_residue_coeff_comp_mk τ hτ).symm
  refine { w := hw, isColimit' := ⟨?_⟩ }
  refine PushoutCocone.isColimitAux' (PushoutCocone.mk k β hw) ?_
  intro s
  have hs (r : R) : s.inl.hom (φ.hom r) = s.inr.hom (μ.hom r) :=
    congrArg (fun f : CommRingCat.of R ⟶ s.pt => f.hom r) s.condition
  have hμ : μ.hom τ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hτ0 : s.inl.hom (φ.hom τ) = 0 :=
    (hs τ).trans ((congrArg s.inr.hom hμ).trans (map_zero s.inr.hom))
  let m : tauClosedRing τ hτ →+* s.pt :=
    Ideal.Quotient.lift (tauParameterCut τ hτ) s.inl.hom (by
      intro x hx
      change x ∈ Ideal.span {φ.hom τ} at hx
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hx
      rw [hb, map_mul, hτ0, zero_mul])
  let d : C ⟶ s.pt := CommRingCat.ofHom m
  have hdL : k ≫ d = s.inl := by
    apply CommRingCat.hom_ext
    change m.comp (Ideal.Quotient.mk (tauParameterCut τ hτ)) = s.inl.hom
    exact Ideal.Quotient.lift_comp_mk _ _ _
  have hdR : β ≫ d = s.inr := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    have hsurj : Function.Surjective μ.hom := Ideal.Quotient.mk_surjective
    intro b
    obtain ⟨r, rfl⟩ := hsurj b
    change m (β.hom (μ.hom r)) = s.inr.hom (μ.hom r)
    have hb : β.hom (μ.hom r) = k.hom (φ.hom r) :=
      (congrArg (fun f : CommRingCat.of R ⟶ C => f.hom r) hw).symm
    have hr : m (k.hom (φ.hom r)) = s.inl.hom (φ.hom r) :=
      congrArg (fun f : Q ⟶ s.pt => f.hom (φ.hom r)) hdL
    exact (congrArg m hb).trans (hr.trans (hs r))
  refine ⟨d, hdL, hdR, ?_⟩
  intro e he _
  change k ≫ e = s.inl at he
  apply CommRingCat.hom_ext
  apply RingHom.ext
  have hsurj : Function.Surjective k.hom := Ideal.Quotient.mk_surjective
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  exact congrArg (fun f : Q ⟶ s.pt => f.hom a) (he.trans hdL.symm)

theorem original_physical_tau_parameter_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ))))
      (Spec.map (CommRingCat.ofHom (originalPhysicalTauResidueCoeff τ hτ)))
      (firstDNCActualTauChartι τ hτ ≫ firstDNCFirstBlowupToParameterSpec τ)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))))) := by
  rw [original_native_tau_chart_parameter_arrow]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (original_physical_tau_ring_pushout τ hτ)

end
end BiranII.OriginalPhysicalTauCartesian
