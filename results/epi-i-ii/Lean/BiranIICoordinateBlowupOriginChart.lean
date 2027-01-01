import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
import Mathlib.RingTheory.MvPolynomial.Ideal
import BiranIISurjectiveKernelSquare

/-! The polynomial coordinate chart's actual fibre over its origin.
Used as the target of the genuine original native tensor square. -/
namespace BiranII.CoordinateBlowupOriginChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u v

variable {σ : Type v} {k : Type (max u v)} [CommRing k] (a : σ)
local notation "P" => (MvPolynomial σ k)
local notation "pivot" => (Ideal.span ({MvPolynomial.X a} : Set P))
local notation "const" => (MvPolynomial.constantCoeff : P →+* k)
local notation "s" => (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set σ) a)

private theorem ker_model_const :
    RingHom.ker const = Ideal.span (MvPolynomial.X '' (Set.univ : Set σ)) := by
  classical
  let z : P →ₐ[k] P :=
    MvPolynomial.aeval (fun i => if i ∈ (Set.univ : Set σ)ᶜ then MvPolynomial.X i else 0)
  have hz : z.toRingHom = (MvPolynomial.C : k →+* P).comp const := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [z]
    · intro i
      simp [z]
  have hK : Ideal.span (MvPolynomial.X '' (Set.univ : Set σ)) = RingHom.ker z.toRingHom :=
    MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := k) (Set.univ : Set σ)
  rw [hK, hz, RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective σ k)]

theorem coordinate_blowup_origin_kernel_map :
    Ideal.map (AlgHom.toRingHom s) (RingHom.ker const) = pivot := by
  classical
  rw [ker_model_const, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    by_cases h : j = a
    · subst j
      change s (MvPolynomial.X a) ∈ pivot
      rw [TauCeti.coordinateBlowupSubst_X_pivot]
      exact Ideal.mem_span_singleton_self (MvPolynomial.X a)
    · change s (MvPolynomial.X j) ∈ pivot
      rw [TauCeti.coordinateBlowupSubst_X_of_mem _ _ hj h]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (MvPolynomial.X a))
  · apply Ideal.span_le.mpr
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    apply Ideal.subset_span
    refine ⟨MvPolynomial.X a, ⟨a, Set.mem_univ _, rfl⟩, ?_⟩
    exact TauCeti.coordinateBlowupSubst_X_pivot (R := k) (Set.univ : Set σ) a

theorem coordinate_blowup_origin_chart_cartesian :
    let κ : k →+* P ⧸ pivot := (Ideal.Quotient.mk pivot).comp MvPolynomial.C
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk pivot)))
      (Spec.map (CommRingCat.ofHom κ)) (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom s)))
      (Spec.map (CommRingCat.ofHom const)) := by
  intro κ
  classical
  let q : P →+* P ⧸ pivot := Ideal.Quotient.mk pivot
  have hsurj : Function.Surjective const := fun b => ⟨MvPolynomial.C b, by simp⟩
  have hK : Ideal.map (AlgHom.toRingHom s) (RingHom.ker const) = RingHom.ker q :=
    (coordinate_blowup_origin_kernel_map a).trans (Ideal.mk_ker (I := pivot)).symm
  have h : q.comp (AlgHom.toRingHom s) = κ.comp const := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change q (s (MvPolynomial.C b)) = q (MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.C b)))
      simp only [MvPolynomial.constantCoeff_C]
      exact congrArg q ((s : P →ₐ[k] P).commutes b)
    · intro j
      have hj : MvPolynomial.X j ∈ RingHom.ker const := RingHom.mem_ker.mpr (by simp)
      have hq : (AlgHom.toRingHom s) (MvPolynomial.X j) ∈ RingHom.ker q :=
        hK ▸ Ideal.mem_map_of_mem (AlgHom.toRingHom s) hj
      simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero]
      exact RingHom.mem_ker.mp hq
  have HP := BiranII.SurjectiveKernelSquare.isPushout_of_surjective_ker_map
    (AlgHom.toRingHom s) const q κ hsurj Ideal.Quotient.mk_surjective h hK
  exact isPullback_SpecMap_of_isPushout _ _ _ _ HP

end
end BiranII.CoordinateBlowupOriginChart
