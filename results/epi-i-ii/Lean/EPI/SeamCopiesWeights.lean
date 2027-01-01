import EPI.SeamCopiesTransport

/-! A global polynomial coordinate separates the sections at every prime of the base. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {K : Type u} [Field K] (f : Z ⟶ SpecOf K) (r : Fin n → K)
def value (a : K) : SpecOf K ⟶ SpecOf (Polynomial K) :=
  LineScheme.pull (aeval a)

theorem value_inj {a b : K} {x y : SpecOf K} (h : value a x = value b y) : a = b := by
  have w : Polynomial.X - C a ∈ (value a x).asIdeal := by
    change aeval a (Polynomial.X - C a) ∈ x.asIdeal
    simp
  rw [h] at w
  change aeval b (Polynomial.X - C a) ∈ y.asIdeal at w
  simp only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply] at w
  by_contra t
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ w
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm t))))

def weight : total n Z ⟶ SpecOf (Polynomial K) :=
  Sigma.desc (f:=family n Z) (fun i => f ≫ value (r i))

theorem weight_copy (i : Fin n) : sectionOf Z i ≫ weight f r = f ≫ value (r i) :=
  Sigma.ι_comp_desc _ _

theorem weight_apply (i : Fin n) (x : Z) :
    weight f r (sectionOf Z i x) = value (r i) (f x) := by
  rw [← Scheme.Hom.comp_apply,weight_copy,Scheme.Hom.comp_apply]

theorem label_of_weight (d : Function.Injective r) (x y : total n Z)
    (l : weight f r x = weight f r y) (i : Fin n) (t : x ∈ Set.range (sectionOf Z i)) :
    y ∈ Set.range (sectionOf Z i) := by
  obtain ⟨u,rfl⟩ := t
  obtain ⟨j,v,rfl⟩ := cover y
  rw [weight_apply,weight_apply] at l
  obtain rfl := d (value_inj l)
  exact ⟨v,rfl⟩

end
end EPI.Incidence.Coble.Copies
