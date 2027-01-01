import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The literal affine ideal of the absolute mark (p, 0) on A[X], with
X the original parameter. The selected-chart gate is equality of the whole
scheme fibre, not merely a selected point lying in it. -/

namespace BiranII.OriginalAbsoluteAffineTauCenter
set_option autoImplicit false

universe u
variable {A B k : Type u} [CommRing A] [CommRing B] [CommRing k]

private theorem constant_comp_C :
    (Polynomial.constantCoeff : Polynomial A →+* A).comp Polynomial.C = RingHom.id A := by
  apply RingHom.ext
  intro a
  change (Polynomial.C a).coeff 0 = a
  exact Polynomial.coeff_C_zero

private theorem constant_surjective :
    Function.Surjective (Polynomial.constantCoeff : Polynomial A →+* A) :=
  fun a => ⟨Polynomial.C a, Polynomial.coeff_C_zero⟩

private theorem zero_eval_is_residue_after_constant (ρ : A →+* k) :
    Polynomial.eval₂RingHom ρ (0 : k) = ρ.comp Polynomial.constantCoeff := by
  apply Polynomial.ringHom_ext
  · intro a
    change Polynomial.eval₂ ρ 0 (Polynomial.C a) = ρ ((Polynomial.C a).coeff 0)
    rw [Polynomial.eval₂_C, Polynomial.coeff_C_zero]
  · change Polynomial.eval₂ ρ 0 (Polynomial.X : Polynomial A) =
      ρ ((Polynomial.X : Polynomial A).coeff 0)
    rw [Polynomial.eval₂_X, Polynomial.coeff_X_zero, map_zero]

private theorem constant_of_extension (I : Ideal A) :
    (I.map Polynomial.C).map Polynomial.constantCoeff = I := by
  rw [Ideal.map_map Polynomial.C Polynomial.constantCoeff, constant_comp_C, Ideal.map_id]

theorem actual_absolute_affine_tau_center (ρ : A →+* k) :
    RingHom.ker (Polynomial.eval₂RingHom ρ (0 : k)) =
      (RingHom.ker ρ).map Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial A)) := by
  have h := Ideal.comap_map_of_surjective (Polynomial.constantCoeff : Polynomial A →+* A)
    constant_surjective ((RingHom.ker ρ).map Polynomial.C)
  change (((RingHom.ker ρ).map Polynomial.C).map Polynomial.constantCoeff).comap
      Polynomial.constantCoeff =
    (RingHom.ker ρ).map Polynomial.C ⊔
      RingHom.ker (Polynomial.constantCoeff : Polynomial A →+* A) at h
  rw [constant_of_extension, Polynomial.ker_constantCoeff] at h
  rw [zero_eval_is_residue_after_constant, ← RingHom.comap_ker]
  exact h

private theorem constant_of_extension_sup_X (I : Ideal A) :
    ((I.map Polynomial.C) ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial A))).map
      Polynomial.constantCoeff = I := by
  rw [Ideal.map_sup, constant_of_extension, ← Polynomial.ker_constantCoeff,
    RingHom.map_ker, sup_bot_eq]

theorem actual_absolute_affine_tau_center_map_iff
    (ρ : A →+* k) (σ : B →+* k) (f : A →+* B) :
    (RingHom.ker (Polynomial.eval₂RingHom ρ (0 : k))).map (Polynomial.mapRingHom f) =
      RingHom.ker (Polynomial.eval₂RingHom σ (0 : k)) ↔
        (RingHom.ker ρ).map f = RingHom.ker σ := by
  have hC :
      ((RingHom.ker ρ).map Polynomial.C).map (Polynomial.mapRingHom f) =
        ((RingHom.ker ρ).map f).map Polynomial.C := by
    rw [Ideal.map_map Polynomial.C (Polynomial.mapRingHom f),
      Polynomial.mapRingHom_comp_C, Ideal.map_map f Polynomial.C]
  have hX : Polynomial.mapRingHom f (Polynomial.X : Polynomial A) =
      (Polynomial.X : Polynomial B) := Polynomial.map_X f
  have hspan : (Ideal.span ({Polynomial.X} : Set (Polynomial A))).map
      (Polynomial.mapRingHom f) = Ideal.span ({Polynomial.X} : Set (Polynomial B)) := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  rw [actual_absolute_affine_tau_center ρ, actual_absolute_affine_tau_center σ,
    Ideal.map_sup, hC, hspan]
  constructor
  · intro h
    exact (constant_of_extension_sup_X ((RingHom.ker ρ).map f)).symm.trans
      ((congrArg (Ideal.map (Polynomial.constantCoeff : Polynomial B →+* B)) h).trans
        (constant_of_extension_sup_X (RingHom.ker σ)))
  · intro h
    exact congrArg (fun I : Ideal B => I.map Polynomial.C ⊔
      Ideal.span ({Polynomial.X} : Set (Polynomial B))) h

theorem actual_absolute_affine_tau_center_map_of_whole_fibre
    (ρ : A →+* k) (σ : B →+* k) (f : A →+* B)
    (e : (B ⧸ (RingHom.ker ρ).map f) ≃+* k)
    (he : (e : (B ⧸ (RingHom.ker ρ).map f) →+* k).comp
      (Ideal.Quotient.mk ((RingHom.ker ρ).map f)) = σ) :
    (RingHom.ker (Polynomial.eval₂RingHom ρ (0 : k))).map (Polynomial.mapRingHom f) =
      RingHom.ker (Polynomial.eval₂RingHom σ (0 : k)) := by
  refine (actual_absolute_affine_tau_center_map_iff ρ σ f).2 ?_
  rw [← he, RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker]

theorem actual_absolute_affine_tau_center_map_of_selected_axes
    (ρ : A →+* k) (σ : B →+* k) (f : A →+* B) (x : Fin 2 → A)
    (hpoint : σ.comp f = ρ) (hat : ∀ j, ρ (x j) = 0)
    (haxes : RingHom.ker σ = Ideal.span (Set.range fun j : Fin 2 => f (x j))) :
    (RingHom.ker (Polynomial.eval₂RingHom ρ (0 : k))).map (Polynomial.mapRingHom f) =
      RingHom.ker (Polynomial.eval₂RingHom σ (0 : k)) := by
  refine (actual_absolute_affine_tau_center_map_iff ρ σ f).2 (le_antisymm ?_ ?_)
  · apply Ideal.map_le_iff_le_comap.mpr
    rw [RingHom.comap_ker, hpoint]
  · rw [haxes]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_map_of_mem f (RingHom.mem_ker.mpr (hat j))

end BiranII.OriginalAbsoluteAffineTauCenter
