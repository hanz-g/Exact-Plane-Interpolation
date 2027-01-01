import BiranIINativeOriginalMovingDirectionPrincipalRoster
import EPICobleActualNativeReesExceptionalPrimeOnCut

/-! The literal actual selected radial quotient of the first marked
blowup chart is prime, and its native translated slope is not in
that ideal, after inverting the same base separator. This local
regularity input is independent of the full near-point kernel
and of the global Cartier receiver. -/
namespace BiranII.NativeOriginalClusterNearRegularPair
open EPIOneMarkedRees
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open EPIOneMarkedRees.NativePolynomial
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev nativeNearSlopeShift (p : k × k) (i : Fin 2) (t : k) : NativeChart p i :=
  EPI.Incidence.Coble.PlaneBlowup.slope p i - nativeCoeff p i (MvPolynomial.C t)

private theorem map_sub_read {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x y : A) (r g : B) (hx : f x = r) (hy : f y = g) :
    f (x-y) = r-g :=
  (map_sub f x y).trans (congrArg₂ (· - ·) hx hy)

/-- Independent actual regularity on the same selected radial quotient. -/
theorem actual_native_localized_near_direction_regular
    (p : k × k) (i : Fin 2) (s : R k) (t : k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0) :
    let A := DirectionPrincipalChart p i (nativeCoeff p i s)
    let c := localizedDirectionCoefficient p i (nativeCoeff p i s)
    let r : A := c (radial p i)
    let g : A := c (nativeNearSlopeShift p i t)
    (Ideal.span ({r} : Set A)).IsPrime ∧
      g ∉ Ideal.span ({r} : Set A) ∧
      (∀ x : A, g*x ∈ Ideal.span ({r} : Set A) →
        x ∈ Ideal.span ({r} : Set A)) := by
  let B := NativeChart p i
  let A := DirectionPrincipalChart p i (nativeCoeff p i s)
  let c : B →+* A := localizedDirectionCoefficient p i (nativeCoeff p i s)
  let r : B := radial p i
  let g : B := nativeNearSlopeShift p i t
  let ρ := directionEval p i (t+1)
  have hR : ρ r = 0 :=
    (actual_original_first_direction_mark k p i (t+1)).2.2.1
  have hG : ρ g = 1 := by
    change ρ (EPI.Incidence.Coble.PlaneBlowup.slope p i -
      nativeCoeff p i (MvPolynomial.C t)) = 1
    have hh : ρ (EPI.Incidence.Coble.PlaneBlowup.slope p i) = t+1 :=
      (actual_original_first_direction_mark k p i (t+1)).2.2.2
    have hc : ρ (nativeCoeff p i (MvPolynomial.C t)) = t :=
      (actual_direction_eval_on_original_plane_coefficient p i (t+1) (MvPolynomial.C t)).trans
        (MvPolynomial.eval_C t)
    exact (@map_sub_read B k inferInstance inferInstance ρ
      (EPI.Incidence.Coble.PlaneBlowup.slope p i) (nativeCoeff p i (MvPolynomial.C t))
      (t+1) t hh hc).trans (add_sub_cancel_left t 1)
  have hLe : Ideal.span ({r} : Set B) ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact RingHom.mem_ker.mpr hR
  have hSep : nativeCoeff p i s ∉ Ideal.span ({r} : Set B) := by
    intro h
    exact (actual_direction_base_separator_nonzero p i s hs (t+1))
      (RingHom.mem_ker.mp (hLe h))
  have hShift : g ∉ Ideal.span ({r} : Set B) := by
    intro h
    exact one_ne_zero (hG.symm.trans (RingHom.mem_ker.mp (hLe h)))
  obtain ⟨hPrime,hNot⟩ :=
    nativePolynomial_radiusIdeal_prime_and_nonmem_after_cut p i s g hSep hShift
  change (Ideal.span ({c r} : Set A)).IsPrime ∧ c g ∉ Ideal.span ({c r} : Set A) ∧
      (∀ x : A, c g*x ∈ Ideal.span ({c r} : Set A) →
        x ∈ Ideal.span ({c r} : Set A))
  exact ⟨hPrime,hNot,fun x hx => (hPrime.mem_or_mem hx).resolve_left hNot⟩


end
end BiranII.NativeOriginalClusterNearRegularPair
