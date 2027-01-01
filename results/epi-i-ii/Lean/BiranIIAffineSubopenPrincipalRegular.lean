import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat

namespace BiranII.AffineSubopenPrincipalRegular
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
noncomputable section
universe u

/-- A regular generator of the actual ideal sheaf over an affine open
remains a regular generator over each smaller affine open. The restriction
is exactly the structure-presheaf restriction, not an auxiliary ring map. -/
theorem affine_subopen_principal_regular
    {X : Scheme.{u}} (I : X.IdealSheafData) {U V : X.affineOpens} (h : V ≤ U)
    (a : Γ(X, U.val)) (hI : I.ideal U = Ideal.span ({a} : Set Γ(X, U.val)))
    (ha : IsSMulRegular Γ(X, U.val) a) :
    let r : Γ(X, U.val) ⟶ Γ(X, V.val) := X.presheaf.map (homOfLE h).op
    I.ideal V = Ideal.span ({r a} : Set Γ(X, V.val)) ∧
      IsSMulRegular Γ(X, V.val) (r a) := by
  intro r
  refine ⟨?_, ?_⟩
  · calc
      I.ideal V = (I.ideal U).map r.hom := (I.map_ideal h).symm
      _ = Ideal.span ({r a} : Set Γ(X, V.val)) := by
        simp only [hI, Ideal.map_span, Set.image_singleton]
  · let f : X ⟶ X := 𝟙 X
    have hVU : V.val ≤ f ⁻¹ᵁ U.val := h
    have hf : (f.appLE U.val V.val hVU).hom.Flat := f.flat_appLE U.property V.property hVU
    have he : f.appLE U.val V.val hVU = r := rfl
    rw [he] at hf
    let _ : Algebra Γ(X, U.val) Γ(X, V.val) := r.hom.toAlgebra
    have : Module.Flat Γ(X, U.val) Γ(X, V.val) := hf
    simpa only [RingHom.algebraMap_toAlgebra] using ha.of_flat (S := Γ(X, V.val))

end
end BiranII.AffineSubopenPrincipalRegular
