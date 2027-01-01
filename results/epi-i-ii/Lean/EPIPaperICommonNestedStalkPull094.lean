import EPIPaperICommonNormalDirectionsKS094
import EPIUnitQuotientPullback

/-! I 2.6. Pulling a row back to the curve with a stalkwise projective quotient. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.SheafOfModules
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. An arbitrary further pullback preserves left exactness over stalkwise projective quotients. -/
variable {A B : X.Modules}
  [∀ x : X, Module.Projective (X.presheaf.stalk x) (B.presheaf.stalk x)]

theorem projective_split (P : ExtRow A B) (x : X) :
    ∃ l : P.E.presheaf.stalk x →ₗ[X.presheaf.stalk x] A.presheaf.stalk x,
      l.comp (P.i.stalkₗ x) = LinearMap.id := by
  have hi := P.i.stalkₗ_injective_of_mono x
  have hp := P.p.stalkₗ_surjective_of_epi x
  have h := exact_stalkₗ_of_exact P.short.exact x
  exact ((h.split_tfae hi hp).out 1 2).mp
    (Module.projective_lifting_property (P.p.stalkₗ x) LinearMap.id hp)

/-- No flatness assumption on the morphism used to restrict the row. -/
theorem projective_pull_mono (P : ExtRow A B) (g : Y ⟶ X) :
    Mono ((pullback g).map P.i) := by
  let φ := g.toRingCatSheafHom
  change Mono ((SheafOfModules.pullback φ).map P.i)
  rw [SheafOfModules.mono_iff_forall_injective_stalkMapCommRing]
  intro y
  let _ := stalkAlgebra φ y
  let f := PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) (g y) P.i.val
  have hb := injective_extend ↑(TopCat.Presheaf.stalk Y.sheaf.obj y) f (projective_split P (g y))
  have t (a) := DFunLike.congr_fun (pullbackStalkEquiv_naturality φ A y P.i)
    ((pullbackStalkEquiv φ A y).symm a)
  intro a b h
  apply (pullbackStalkEquiv φ A y).symm.injective
  apply hb
  apply (pullbackStalkEquiv φ P.E y).injective
  have w := t a
  have z := t b
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] at w z
  exact w.trans (h.trans z.symm)
end

end
end EPI.Incidence.NormalDirections.Nested
