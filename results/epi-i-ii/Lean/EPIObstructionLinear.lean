import EPISectionBoundaryTower

/-! Test a coefficient map on generators of the infinitesimal ideal.
No basis or splitting of that ideal, or of the cohomology group, is
required. Relations among the generators are allowed. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] {Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
  {Q A L : Z.Modules}

theorem Hmap_add (a b : A ⟶ L) (n : ℕ) (x : Cohomology A n) :
    cohomologyMap (a+b) n x = cohomologyMap a n x + cohomologyMap b n x :=
  congrArg (fun f : (cohomologyFunctor Z n).obj A ⟶ (cohomologyFunctor Z n).obj L => f x)
    ((cohomologyFunctor Z n).map_add (f := a) (g := b))

/-- Linear dependence on a tangent vector follows from the values
on the generators, even for a redundant set of generators. -/
theorem linear_on (u : ι → (Q ⟶ A)) (r : V → (A ⟶ L))
    (joint : ∀ a b : A ⟶ L, (∀ i, u i ≫ a = u i ≫ b) → a = b)
    (q : ι → (Q ⟶ L)) (t : ι → V →ₗ[k] k)
    (hr : ∀ v i, u i ≫ r v = q i ≫ globalSectionsSmul L (baseRingToGlobalSections k Z (t i v)))
    (n : ℕ) (x : Cohomology A n) :
    ∃ F : V →ₗ[k] Cohomology L n, ∀ v, F v = cohomologyMap (r v) n x := by
  have add (v w : V) : r (v+w) = r v + r w := by
    apply joint
    intro i
    rw [hr,map_add,map_add,globalSectionsSmul_add,Preadditive.comp_add,Preadditive.comp_add,
      hr,hr]
  have scale (c : k) (v : V) :
      r (c • v) = r v ≫ globalSectionsSmul L (baseRingToGlobalSections k Z c) := by
    apply joint
    intro i
    rw [hr,(t i).map_smul,smul_eq_mul,map_mul,globalSectionsSmul_mul,← Category.assoc,
      ← Category.assoc,hr]
  refine ⟨{ toFun := fun v => cohomologyMap (r v) n x
            map_add' := fun v w => by rw [add,Hmap_add]
            map_smul' := fun c v => ?_ },fun _ => rfl⟩
  rw [scale,Hmap_comp]
  rfl

end
end EPI.ExtRow
