import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.AlgebraicGeometry.Properties

/-! Restrictions of the ideal module sheaf on nested affine opens. A sheaf isomorphism on the entire over-site would require a further argument. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry Scheme.Modules
noncomputable section
universe u
variable {X : Scheme.{u}} (J : X.IdealSheafData)
variable (U : X.affineOpens) (g : Γ(X, U))
  (hJ : J.ideal U = Ideal.span {g}) (hg : IsRightRegular g)

def affineIdealTrivialization : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(J.sheaf, (U : X.Opens)) := by
  let M : Γ(X, U) →ₗ[Γ(X, U)] Γ(J.sheaf, (U : X.Opens)) :=
    { toFun := fun a => J.sectionMk (a * g) (by
        rw [J.sections_eq_ideal U, hJ]
        exact Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩)
      map_add' := fun a b => by
        apply J.sheafι_app_injective (U : X.Opens)
        exact add_mul a b g
      map_smul' := fun a b => by
        apply J.sheafι_app_injective (U : X.Opens)
        exact mul_assoc a b g }
  refine LinearEquiv.ofBijective M ⟨?_, ?_⟩
  · intro a b h
    exact hg (congrArg (Scheme.Modules.Hom.app J.sheafι (U : X.Opens)) h)
  · intro s
    let z : Γ(X, U) := Scheme.Modules.Hom.app J.sheafι (U : X.Opens) s
    have hs : z ∈ J.sections U := J.sheafι_app_mem (U : X.Opens) s
    rw [J.sections_eq_ideal U, hJ] at hs
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hs
    exact ⟨a, J.sheafι_app_injective (U : X.Opens) ha⟩

theorem affineIdealTrivialization_apply (a : Γ(X, U)) :
    Scheme.Modules.Hom.app J.sheafι (U : X.Opens) (affineIdealTrivialization J U g hJ hg a) =
      a * g := rfl

variable (V : X.affineOpens) (i : V ≤ U)

def affineIdealRestrictedGenerator : Γ(X, V) :=
  X.presheaf.map (homOfLE i).op g

include hJ in
theorem affineIdealRestrictedGenerator_span :
    J.ideal V = Ideal.span {affineIdealRestrictedGenerator U g V i} := by
  change J.ideal V = Ideal.span {(X.presheaf.map (homOfLE i).op).hom g}
  rw [← J.map_ideal i, hJ, Ideal.map_span, Set.image_singleton]

theorem affineIdealTrivialization_naturality
    (hgv : IsRightRegular (affineIdealRestrictedGenerator U g V i)) (a : Γ(X, U)) :
    J.sheaf.presheaf.map (homOfLE i).op (affineIdealTrivialization J U g hJ hg a) =
    affineIdealTrivialization J V (affineIdealRestrictedGenerator U g V i)
      (affineIdealRestrictedGenerator_span J U g hJ V i) hgv
      (X.presheaf.map (homOfLE i).op a) := by
  apply J.sheafι_app_injective (V : X.Opens)
  let ι : (V : X.Opens) ⟶ (U : X.Opens) := homOfLE i
  have hn := J.sheafι_app_map ι (affineIdealTrivialization J U g hJ hg a)
  refine hn.trans ?_
  simp only [affineIdealTrivialization_apply, map_mul, affineIdealRestrictedGenerator]
  rfl

variable [IsIntegral X] [Nonempty (V : X.Opens)]
theorem affineIdealRestrictedGenerator_regular (hgn : g ≠ 0) :
    IsRightRegular (affineIdealRestrictedGenerator U g V i) := by
  have hgV : affineIdealRestrictedGenerator U g V i ≠ 0 := by
    intro he
    apply hgn
    apply map_injective_of_isIntegral X (homOfLE i)
    rw [map_zero]
    exact he
  exact (IsRegular.of_ne_zero hgV).right

end
end BiranII
