import BiranIINativeAlgebraicFamilySimultaneousRestrictions

namespace BiranII.NativeAlgebraicFamilySimultaneousRestrictions.LiteralAudit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open BiranII.NativeConstantPointTest BiranII.NativeAlgebraicFamilyJointBundle
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem literal_actual_native_algebraic_family_simultaneous_restrictions
    {R : CommRingCat.{u}} (hR : IsField R)
    (hAlg : @IsAlgClosed R hR.toField) [CharZero R]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : ι → Over (Spec R)) (hIrred : ∀ i, IrreducibleSpace (A i).left)
    (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    {V : ModuleCat.{u} R} [Module.Finite R V] (d c : ι → ℕ)
    (ρ : ∀ i, V ⟶ ModuleCat.of R (Fin (d i) → R))
    (a : ∀ i, (Scheme.Modules.pullback (A i).hom).obj
      ((tilde.functor R).obj (ModuleCat.of R (Fin (d i) → R))) ⟶ (Q i).obj)
    (hCodim : letI : Field R := hR.toField
      ∀ i (q : Over.mk (𝟙 (Spec R)) ⟶ A i),
        BiranII.codim (LinearMap.ker (nativeConstantPointTestHom (Over.w q) (a i)).hom) = c i)
    (hTrans : letI : Field R := hR.toField
      ∀ i (U : Submodule R (Fin (d i) → R)),
        ∃ q : Over.mk (𝟙 (Spec R)) ⟶ A i,
          BiranII.transverse U
            (LinearMap.ker (nativeConstantPointTestHom (Over.w q) (a i)).hom)) :
    letI : Field R := hR.toField
    ∃ (q₀ : Over.mk (𝟙 (Spec R)) ⟶ ∏ᶜ A) (y₀ : Spec R) (U : (∏ᶜ A).left.Opens),
      q₀.left y₀ ∈ U ∧ Dense (U : Set (∏ᶜ A).left) ∧
      ∀ (q : Over.mk (𝟙 (Spec R)) ⟶ ∏ᶜ A) (y : Spec R), q.left y ∈ U →
      let hJ (J : Finset ι) := (Module.finrank R
        (⨅ i ∈ J, LinearMap.ker (ρ i).hom : Submodule R V) : ℤ)
      let u := (Module.finrank R (⨅ i ∈ (Finset.univ : Finset ι),
        (LinearMap.ker (nativeConstantPointTestHom (Over.w (q ≫ Pi.π A i))
          (a i)).hom).comap (ρ i).hom : Submodule R V) : ℤ)
      (∀ J ⊆ (Finset.univ : Finset ι), hJ J - ∑ i ∈ Finset.univ \ J, (c i : ℤ) ≤ u) ∧
        ∃ J ⊆ (Finset.univ : Finset ι), hJ J - ∑ i ∈ Finset.univ \ J, (c i : ℤ) = u := by
  let _ : Field R := hR.toField
  obtain ⟨q₀,y₀,U,hU,hDense,hBest⟩ :=
    actual_native_algebraic_family_simultaneous_restrictions
      hR hAlg A hIrred Q d c ρ a hCodim hTrans
  refine ⟨q₀,y₀,U,hU,hDense,?_⟩
  intro q y hy
  have hBounds := hBest q y hy
  unfold BiranII.bestCorner at hBounds
  have hEmpty (J : Finset ι) :
      BiranII.outerCount (fun i => (ρ i).hom) ((∅ : Finset ι) ∪ J) =
        BiranII.outerCount (fun i => (ρ i).hom) J :=
    congrArg (BiranII.outerCount (fun i => (ρ i).hom)) (Finset.empty_union J)
  let H : Finset ι → ℤ := fun J => (Module.finrank R
    (⨅ i ∈ J, LinearMap.ker (ρ i).hom : Submodule R V) : ℤ)
  let w : ℤ := (Module.finrank R (⨅ i ∈ (Finset.univ : Finset ι),
    (LinearMap.ker (nativeConstantPointTestHom (Over.w (q ≫ Pi.π A i))
      (a i)).hom).comap (ρ i).hom : Submodule R V) : ℤ)
  have hHJ (J : Finset ι) :
      BiranII.outerCount (fun i => (ρ i).hom) J = H J := by
    rfl
  have hw :
      (Module.finrank R (BiranII.accepted (fun i => (ρ i).hom)
        (fun i => nativeAlgebraicFamilySubspace (a i) (q ≫ Pi.π A i))
        Finset.univ) : ℤ) = w := by
    rfl
  change (∀ J ⊆ (Finset.univ : Finset ι),
      H J - ∑ i ∈ Finset.univ \ J, (c i : ℤ) ≤ w) ∧
    ∃ J ⊆ (Finset.univ : Finset ι), H J - ∑ i ∈ Finset.univ \ J, (c i : ℤ) = w
  constructor
  · intro J hJ
    have hb := hBounds.1 J hJ
    rw [hEmpty J,hHJ J,hw] at hb
    exact hb
  · obtain ⟨J,hJ,hb⟩ := hBounds.2
    refine ⟨J,hJ,?_⟩
    rw [hEmpty J,hHJ J,hw] at hb
    exact hb

end
end BiranII.NativeAlgebraicFamilySimultaneousRestrictions.LiteralAudit
