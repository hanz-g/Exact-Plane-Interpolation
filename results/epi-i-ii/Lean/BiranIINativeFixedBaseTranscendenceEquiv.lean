import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! A prescribed equivalence of actual transcendence bases extends to an
algebra equivalence fixing the coefficient field and reading the prescribed
basis elements exactly. -/
namespace BiranII.NativeFixedBaseTranscendenceEquiv
set_option autoImplicit false
noncomputable section
universe u

theorem actual_fixed_base_transcendence_equiv
    (R K L : Type u) [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [IsAlgClosed K] [IsAlgClosed L]
    {I J : Type u} (v : I → K) (w : J → L)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w)
    (e : I ≃ J) :
    ∃ f : K ≃ₐ[R] L, ∀ i : I, f (v i) = w (e i) := by
  let A := Algebra.adjoin R (Set.range v)
  let B := Algebra.adjoin R (Set.range w)
  let _ : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let _ : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let g : A ≃ₐ[R] B :=
    hv.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans hw.1.aevalEquiv)
  let f : K ≃+* L := IsAlgClosure.equivOfEquiv K L g.toRingEquiv
  have hf (a : A) : f (algebraMap A K a) = algebraMap B L (g a) :=
    IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv a
  have hfix (r : R) : f (algebraMap R K r) = algebraMap R L r := by
    rw [IsScalarTower.algebraMap_apply R A K, hf, g.commutes,
      ← IsScalarTower.algebraMap_apply R B L]
  refine ⟨AlgEquiv.ofCommutes f hfix, fun i => ?_⟩
  change f (v i) = w (e i)
  have hvX : algebraMap A K (hv.1.aevalEquiv (MvPolynomial.X i)) = v i := by
    rw [hv.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have hwX : algebraMap B L (hw.1.aevalEquiv (MvPolynomial.X (e i))) = w (e i) := by
    rw [hw.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have hgX : g (hv.1.aevalEquiv (MvPolynomial.X i)) =
      hw.1.aevalEquiv (MvPolynomial.X (e i)) := by
    change hw.1.aevalEquiv ((MvPolynomial.renameEquiv R e)
      (hv.1.aevalEquiv.symm (hv.1.aevalEquiv (MvPolynomial.X i)))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  rw [← hvX, hf, hgX, hwX]

end
end BiranII.NativeFixedBaseTranscendenceEquiv
