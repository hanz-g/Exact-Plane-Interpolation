import EPI.SeamLineSchemeAffine
import EPI.SeamLineSchemeInversion

/-! An actual line scheme, with a cartesian square of its two standard charts. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
instance open_inc (K : Type u) [Field K] : IsOpenImmersion (pull (inc K)) :=
  IsOpenImmersion.of_isLocalization (S:=Common K) (X : Polynomial K)

instance iso_swap (K : Type u) [Field K] : IsIso (pull (swap K)) := by
  have t : pull (swap K) ≫ pull (swap K) = 𝟙 _ := by
    rw [← pull_comp,swap_twice,pull_id]
  exact ⟨pull (swap K),t,t⟩

instance open_opposite (K : Type u) [Field K] : IsOpenImmersion (pull (opposite K)) := by
  rw [← swap_inc,pull_comp]
  infer_instance

/-- The projective line in its two-chart presentation. -/
abbrev line (K : Type u) [Field K] : Scheme.{u} :=
  pushout (pull (inc K)) (pull (opposite K))

def chart (K : Type u) [Field K] (i : Fin 2) : affine (Polynomial K) ⟶ line K :=
  if i = 0 then pushout.inl _ _ else pushout.inr _ _

instance open_chart (K : Type u) [Field K] (i : Fin 2) : IsOpenImmersion (chart K i) := by
  fin_cases i
  · exact inferInstanceAs (IsOpenImmersion (pushout.inl (pull (inc K)) (pull (opposite K))))
  · exact inferInstanceAs (IsOpenImmersion (pushout.inr (pull (inc K)) (pull (opposite K))))

theorem intersection (K : Type u) [Field K] :
    IsPullback (pull (inc K)) (pull (opposite K)) (chart K 0) (chart K 1) :=
  Scheme.isPullback_pushout_of_isOpenImmersion _ _

theorem cover (K : Type u) [Field K] (x : line K) :
    ∃ (i : Fin 2) (y : affine (Polynomial K)), chart K i y = x := by
  have t := Scheme.range_pushout_inl_union_range_pushout_inr (pull (inc K)) (pull (opposite K))
  rcases (Set.ext_iff.mp t x).mpr trivial with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact ⟨0,y,rfl⟩
  · exact ⟨1,y,rfl⟩

end
end EPI.Incidence.Coble.LineScheme
