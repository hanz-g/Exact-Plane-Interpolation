import EPIPaperICommonSymmetricOverField

/-! An isomorphism fixing the two ends carries adapted pairs to adapted pairs. In corresponding frames it preserves every coefficient. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {V' : X.Modules} {j : D ⟶ V} {q : V ⟶ W} {z : j ≫ q = 0}
  {j' : D ⟶ V'} {q' : V' ⟶ W} {b : Pair V U} {b' : Pair V' U}

theorem match_pair [D.IsQuasicoherent] [W.IsQuasicoherent]
    (a : (ShortComplex.mk j q z).ShortExact)
    (g : V ≅ V') (p : j ≫ g.hom = j') (r : g.inv ≫ q = q')
    (h : IsAffineOpen U) {e : LineFrame D U} (t : Adapted j' q' e b') :
    ∃ b : Pair V U, Adapted j q e b ∧ ∀ i, g.hom.app U (b i) = b' i := by
  obtain ⟨w,v⟩ := t.projects
  have k : q.app U (g.inv.app U (b' true)) = w.section₀ := by
    change (g.inv ≫ q).app U _ = _
    rwa [r]
  obtain ⟨b,l,d⟩ := adapted a h e w _ k
  refine ⟨b,l,fun i => ?_⟩
  cases i
  · rw [← l.includes,← t.includes,← p]
    rfl
  rw [d]
  exact ConcreteCategory.congr_hom ((sectionsFunctor U).mapIso g).inv_hom_id (b' true)

theorem match_write (g : V ⟶ V') (p : ∀ i, g.app U (b i) = b' i)
    (x : Fin (m+1) → Γ(X,U)) :
    ModuleCat.symmetricPower.map ((sectionsFunctor U).map g) m (write b m x) =
      write b' m x := by
  apply Subtype.ext
  let f := (sectionsFunctor U).map g
  have u : ∀ i, f (b i) = b' i := p
  rw [ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ]
  have e := map_val f.hom b x
  change SymmetricAlgebra.mapₛₗ f.hom _ =
    form _ (SymmetricAlgebra.ι _ _ (f (b false))) (SymmetricAlgebra.ι _ _ (f (b true))) x at e
  rw [u,u] at e
  exact e.trans (write_val b' x).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
