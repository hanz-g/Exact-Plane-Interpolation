import EPIFibreParameter
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness

/-! If multiplication by the parameter is exact against itself,
the actual quotient by its image is canonically its kernel. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (m : A ⟶ A) (p : A ⟶ B)
  (z : m ≫ m = 0) (w : m ≫ p = 0) [Epi p]
  (q : (ShortComplex.mk m p w).Exact) (e : (ShortComplex.mk m m z).Exact)

include q e in
theorem factor :
    ∃ (i : B ⟶ A) (v : i ≫ p = 0),
      (ShortComplex.mk i p v).ShortExact ∧ m = p ≫ i := by
  let S := ShortComplex.mk m p w
  have he : Epi S.g := inferInstanceAs (Epi p)
  let R := e.rightHomologyDataOfIsColimitCokernelCofork (CokernelCofork.ofπ p w)
    q.gIsCokernel
  let i : B ⟶ A := R.g'
  have hi : Mono i := e.mono_g' R
  have k : p ≫ i = m := R.p_g'
  have v : i ≫ p = 0 := (cancel_epi p).mp (by rw [← Category.assoc,k,w,comp_zero])
  let T := ShortComplex.mk i p v
  let φ : S ⟶ T := ShortComplex.homMk p (𝟙 A) (𝟙 B)
    (k.trans (Category.comp_id m).symm) ((Category.id_comp p).trans (Category.comp_id p).symm)
  have hx : Epi φ.τ₁ := inferInstanceAs (Epi p)
  have hy : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 A))
  have hz : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 B))
  exact ⟨i,v,ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp q) hi he,k.symm⟩

end
end EPI.ExtRow.Thickening
