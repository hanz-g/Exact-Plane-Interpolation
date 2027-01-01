import BiranIIActualDNCPolynomialCoordinates
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Marked evaluation on the original first Rees τ chart. The parameters q are
specified, not identified here with any separate family section morphism. -/
namespace BiranII
open MvPolynomial
noncomputable section
universe u
section Polynomial
variable {R : Type u} [CommRing R] (q : Fin 2 → R)

private def horizontalPolynomialSection : MvPolynomial (Fin 2) R →+* R :=
  eval₂Hom (RingHom.id R) q

private def horizontalPolynomialCenter : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span (Set.range (fun i => X i - C (q i)))

private theorem horizontalPolynomialSection_kernel :
    RingHom.ker (horizontalPolynomialSection q) = horizontalPolynomialCenter q := by
  let J := horizontalPolynomialCenter q
  let p : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R ⧸ J := Ideal.Quotient.mk J
  let f := horizontalPolynomialSection q
  have hf : J ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (X i - C (q i)) = 0
    simp [f, horizontalPolynomialSection]
  have hp : p = (p.comp C).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change p (C r) = p (C (f (C r)))
      simp [f, horizontalPolynomialSection]
    · intro i
      have hx : p (X i - C (q i)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
      have hc : p (X i) = p (C (q i)) := sub_eq_zero.mp ((map_sub p _ _).symm.trans hx)
      change p (X i) = p (C (f (X i)))
      simpa [f, horizontalPolynomialSection] using hc
  apply le_antisymm ?_ hf
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change p a = 0
  rw [hp]
  change p (C (f a)) = 0
  have hzero : f a = 0 := ha
  rw [hzero,map_zero,map_zero]


end Polynomial

section Chart
open AlgebraicGeometry
variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (q : Fin 2 → R)

def firstDNCMarkedTauChartEval : firstDNCActualTauChart τ hτ →+* R :=
  (horizontalPolynomialSection q).comp (firstDNCActualCoordinates τ hτ).symm.toRingHom

theorem firstDNCMarkedTauChartEval_comp_coordinate :
    (firstDNCMarkedTauChartEval τ hτ q).comp (firstDNCActualPolyToChart τ hτ) =
      eval₂Hom (RingHom.id R) q := by
  rw [← firstDNCActualCoordinates_toRingHom]
  apply RingHom.ext
  intro p
  let e := firstDNCActualCoordinates τ hτ
  change horizontalPolynomialSection q (e.symm (e p)) = horizontalPolynomialSection q p
  rw [RingEquiv.symm_apply_apply]

theorem firstDNCMarkedTauChartEval_coeff (r : R) :
    firstDNCMarkedTauChartEval τ hτ q
      (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r)) = r := by
  change horizontalPolynomialSection q ((firstDNCActualCoordinates τ hτ).symm
    (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r))) = r
  rw [← firstDNCActualCoordinates_apply_C, RingEquiv.symm_apply_apply]
  exact eval₂Hom_C _ _ _

theorem firstDNCMarkedTauChartEval_ratio (i : Fin 2) :
    firstDNCMarkedTauChartEval τ hτ q (firstDNCActualRatio τ hτ i) = q i := by
  change horizontalPolynomialSection q ((firstDNCActualCoordinates τ hτ).symm
    (firstDNCActualRatio τ hτ i)) = q i
  rw [← firstDNCActualCoordinates_apply_X, RingEquiv.symm_apply_apply]
  exact eval₂Hom_X' _ _ _

theorem firstDNCMarkedTauChartEval_kernel :
    RingHom.ker (firstDNCMarkedTauChartEval τ hτ q) =
      Ideal.span (Set.range fun i => firstDNCActualRatio τ hτ i -
        algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q i))) := by
  let e := firstDNCActualCoordinates τ hτ
  change RingHom.ker ((horizontalPolynomialSection q).comp e.symm.toRingHom) = _
  rw [← RingHom.comap_ker, horizontalPolynomialSection_kernel,
    RingEquiv.toRingHom_eq_coe e.symm, Ideal.comap_symm e, horizontalPolynomialCenter, Ideal.map_span, ← Set.range_comp']
  refine congrArg Ideal.span (congrArg Set.range ?_)
  funext i
  change e (X i - C (q i)) = firstDNCActualRatio τ hτ i -
    algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q i))
  rw [map_sub, firstDNCActualCoordinates_apply_X, firstDNCActualCoordinates_apply_C]

theorem firstDNCMarkedTauChartEval_kernel_pair :
    RingHom.ker (firstDNCMarkedTauChartEval τ hτ q) =
      Ideal.span {firstDNCActualRatio τ hτ 0 -
          algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q 0)),
        firstDNCActualRatio τ hτ 1 -
          algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q 1))} := by
  rw [firstDNCMarkedTauChartEval_kernel]
  let d : Fin 2 → firstDNCActualTauChart τ hτ := fun i =>
    firstDNCActualRatio τ hτ i -
      algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q i))
  change Ideal.span (Set.range d) = Ideal.span {d 0, d 1}
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end Chart
end
end BiranII
