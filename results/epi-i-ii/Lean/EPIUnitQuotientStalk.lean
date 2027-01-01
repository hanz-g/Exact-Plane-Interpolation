import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk
import EPIExtensionRow
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.SheafOfModules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-! A short exact sequence ending in the unit remains left exact on
arbitrary pullback. On each stalk a preimage of 1 gives a splitting. -/
namespace EPI.ExtRow
variable {R M N P : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem left_inverse_of_line (i : M →ₗ[R] N) (p : N →ₗ[R] P) (e : R ≃ₗ[R] P)
    (hi : Function.Injective i) (hp : Function.Surjective p) (h : Function.Exact i p) :
    ∃ l : N →ₗ[R] M, l.comp i = LinearMap.id := by
  obtain ⟨a,ha⟩ := hp (e 1)
  let s := (LinearMap.id (R := R) (M := R)).smulRight a
  have hs : p.comp (s.comp e.symm.toLinearMap) = LinearMap.id := by
    ext x
    change p (e.symm x • a) = x
    rw [p.map_smul,ha,← e.map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]
  have t : ∃ l : P →ₗ[R] N, p.comp l = LinearMap.id := ⟨_,hs⟩
  exact ((h.split_tfae hi hp).out 1 2).mp t

theorem injective_extend (S : Type u) [CommRing S] [Algebra R S] (i : M →ₗ[R] N)
    (h : ∃ l : N →ₗ[R] M, l.comp i = LinearMap.id) :
    Function.Injective (LinearMap.baseChange S i) := by
  obtain ⟨l,hl⟩ := h
  apply Function.LeftInverse.injective (g := LinearMap.baseChange S l)
  intro x
  change (LinearMap.baseChange S l ∘ₗ LinearMap.baseChange S i) x = x
  rw [← LinearMap.baseChange_comp,hl,LinearMap.baseChange_id]
  rfl

variable {X : Scheme.{u}} {A : X.Modules}

abbrev line (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem split_stalk (D : ExtRow A (line X)) (x : X) :
    ∃ l : D.E.presheaf.stalk x →ₗ[X.presheaf.stalk x] A.presheaf.stalk x,
      l.comp (D.i.stalkₗ x) = LinearMap.id :=
  left_inverse_of_line (D.i.stalkₗ x) (D.p.stalkₗ x) (unitStalkLinearEquiv x)
    (D.i.stalkₗ_injective_of_mono x) (D.p.stalkₗ_surjective_of_epi x)
    (exact_stalkₗ_of_exact D.short.exact x)

end EPI.ExtRow
end
