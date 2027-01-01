import BiranIIActualNativeDisjointRationalMarkedBatchTower

/-! Corollary 4.7: on the actual supplied second marked roster,
identify the same two successive disjoint blowups with the combined
ordinary blowup whose labels have been changed by an explicit
bijection. This is a scheme/ideal comparison, independent of
cohomology, Picard classes and rank. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_native_supplied_disjoint_marked_batch_reindex
    {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    (π : X ⟶ Spec (.of k)) [IsSeparated π]
    {A : Type v} {B : Type w} [Fintype A] [Fintype B] {s : ℕ}
    (m : A ⊕ B → (Spec (.of k) ⟶ X))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (hSep : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (σ : A ⊕ B ≃ Fin s) :
    let I : X.IdealSheafData := ⨅ i : A, (m (.inl i)).ker
    let P : X.IdealSheafData := ⨅ t : Fin s, (m (σ.symm t)).ker
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = m (.inr j)),
      let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
      ∃ e : L.blowup ≅ P.blowup,
        e.hom ≫ P.blowupToBase = L.blowupToBase ≫ I.blowupToBase ∧
        (∀ i : A, ((m (σ.symm (σ (.inl i)))).ker.comap P.blowupToBase).comap e.hom =
          ((m (.inl i)).ker.comap I.blowupToBase).comap L.blowupToBase) ∧
        ∀ j : B, ((m (σ.symm (σ (.inr j)))).ker.comap P.blowupToBase).comap e.hom =
          (q j).ker.comap L.blowupToBase := by
  classical
  intro I P q hq L
  let P₀ : X.IdealSheafData := ⨅ i : A ⊕ B, (m i).ker
  obtain ⟨q',hQ,e₀,he₀,_hOld,_hNew⟩ :=
    actual_native_disjoint_rational_marked_batch_tower π m hm hSep
  have hSame : q' = q := funext (fun j => ((hQ j).2.2.2.2 _ (hq j)).symm)
  subst q'
  have hP : P₀ = P := (σ.symm.iInf_comp (g := fun i => (m i).ker)).symm
  have hP' : P₀ = P.comap (Iso.refl X).hom := hP.trans (comap_id P).symm
  let eP : P₀.blowup ≅ P.blowup := blowupIso (Iso.refl X) hP'
  have heP : eP.hom ≫ P.blowupToBase = P₀.blowupToBase :=
    (blowupIso_hom_blowupToBase (Iso.refl X) hP').trans (Category.comp_id _)
  let e : L.blowup ≅ P.blowup := e₀ ≪≫ eP
  have he : e.hom ≫ P.blowupToBase = L.blowupToBase ≫ I.blowupToBase := by
    change (e₀.hom ≫ eP.hom) ≫ P.blowupToBase = _
    rw [Category.assoc,heP]
    exact he₀
  have hIde (M : X.IdealSheafData) :
      (M.comap P.blowupToBase).comap e.hom =
        (M.comap I.blowupToBase).comap L.blowupToBase :=
    (comap_comp M e.hom P.blowupToBase).symm.trans
      ((congrArg (fun f : L.blowup ⟶ X => M.comap f) he).trans
        (comap_comp M L.blowupToBase I.blowupToBase))
  refine ⟨e,he,?_,?_⟩
  · intro i
    rw [σ.symm_apply_apply]
    exact hIde (m (.inl i)).ker
  · intro j
    rw [σ.symm_apply_apply]
    exact (hIde (m (.inr j)).ker).trans
      (congrArg (fun J : I.blowup.IdealSheafData => J.comap L.blowupToBase)
        (hQ j).2.2.2.1.symm)

end
end BiranII.JointOrdinary
