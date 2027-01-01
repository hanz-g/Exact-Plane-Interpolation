import EPIPaperISexticOriginalCobleOldMarkedExceptionalActualChartConstants

/-! Constant values at all actual K-valued points of the original marked
left fibre. The proof factors each K-point through one of the two actual
polynomial charts, not through a separately chosen affine model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_old_Ei_global_functions_same_scalar_at_all_actual_Kpoints
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (s : Γ(OldMarkedFibre₁ K i,⊤)) :
    ∃ c : K, ∀ a : Spec (CommRingCat.of K) ⟶ OldMarkedFibre₁ K i,
      a ≫ OldMarkedFibre₁_toK K i = 𝟙 _ → (originalOldFibreSpecCoefficient a).hom s = c := by
  obtain ⟨c,hc⟩ := original_old_Ei_global_functions_are_same_constant_on_true_charts K i C s
  refine ⟨c,?_⟩
  intro a ha
  let x : Spec (CommRingCat.of K) := (default : PrimeSpectrum K)
  have hx : a x ∈ Set.range (C.arrow 0) ∪ Set.range (C.arrow 1) := by rw [C.cover]; trivial
  have hj : ∃ j : Fin 2, a x ∈ Set.range (C.arrow j) :=
    hx.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨j,hj⟩ := hj
  have hRange : Set.range a ⊆ Set.range (C.arrow j) := by
    rintro _ ⟨y,rfl⟩
    have hy : y = x := Subsingleton.elim (α := PrimeSpectrum K) y x
    exact hy.symm ▸ hj
  let _ : IsOpenImmersion (C.arrow j) := C.open_immersion j
  let b := IsOpenImmersion.lift (C.arrow j) a hRange
  have hb : b ≫ C.arrow j = a := IsOpenImmersion.lift_fac _ _ _
  let f := Spec.preimage b
  have hf : Spec.map f = b := Spec.map_preimage b
  let z : CommRingCat.of K ⟶ CommRingCat.of (Polynomial K) := CommRingCat.ofHom Polynomial.C
  have hB : Spec.map (z ≫ f) = Spec.map (𝟙 (CommRingCat.of K)) := by
    calc
      _ = Spec.map f ≫ Spec.map z := Spec.map_comp z f
      _ = b ≫ (C.arrow j ≫ OldMarkedFibre₁_toK K i) :=
        congrArg₂ (fun u v => u ≫ v) hf (C.projection j).symm
      _ = (b ≫ C.arrow j) ≫ OldMarkedFibre₁_toK K i := (Category.assoc _ _ _).symm
      _ = a ≫ OldMarkedFibre₁_toK K i := congrArg (fun u => u ≫ OldMarkedFibre₁_toK K i) hb
      _ = _ := ha.trans (Spec.map_id _).symm
  have hscalar : f.hom (Polynomial.C c) = c :=
    congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of K => u.hom c) (Spec.map_injective hB)
  have hArrow : Spec.map f ≫ C.arrow j = a :=
    (congrArg (fun u => u ≫ C.arrow j) hf).trans hb
  have hEval : (originalOldFibreSpecCoefficient a).hom s =
      f.hom ((originalOldFibreSpecCoefficient (C.arrow j)).hom s) :=
    congrArg (fun u : Γ(OldMarkedFibre₁ K i,⊤) ⟶ CommRingCat.of K => u.hom s)
      ((congrArg (fun u => originalOldFibreSpecCoefficient u) hArrow.symm).trans
        (originalOldFibreSpecCoefficient_func (C.arrow j) f))
  exact hEval.trans ((congrArg f.hom (hc j)).trans hscalar)

end EPIPaperISexticProj.E0AlgebraicSpecialization
