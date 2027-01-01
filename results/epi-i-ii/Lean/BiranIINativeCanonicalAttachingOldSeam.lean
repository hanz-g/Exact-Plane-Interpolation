import BiranIINativeSelectedAttachingHyperplanePullback

/-! The physical attaching seam and the original prebase marked
attaching seam have one unique isomorphism respecting their actual
inclusions, once the actual canonical plane map is retained. No
choice of projective automorphism or new line is made. -/
namespace BiranII.NativeCanonicalAttachingOldSeam
open AlgebraicGeometry CategoryTheory
open BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_canonical_attaching_old_seam
    {B E E₀ : Scheme.{u}} (b : B ⟶ E) (l : E ⟶ E₀) (w₀ : E₀ ⟶ Proj GP)
    [Mono w₀] (D : B.IdealSheafData) (D₀ : E₀.IdealSheafData)
    (eR : D.subscheme ≅ Proj GL) (eOld : D₀.subscheme ≅ Proj GL)
    (hNew : eR.hom ≫ jL = ((D.subschemeι ≫ b) ≫ l) ≫ w₀)
    (hOld : eOld.hom ≫ jL = D₀.subschemeι ≫ w₀) :
    ∃ e : D.subscheme ≅ D₀.subscheme,
      e.hom ≫ D₀.subschemeι = (D.subschemeι ≫ b) ≫ l ∧
      e.hom ≫ eOld.hom = eR.hom ∧
      ∀ f : D.subscheme ⟶ D₀.subscheme,
        f ≫ D₀.subschemeι = (D.subschemeι ≫ b) ≫ l → f = e.hom := by
  let e := eR ≪≫ eOld.symm
  have he : e.hom ≫ eOld.hom = eR.hom := by simp [e]
  have hInc : e.hom ≫ D₀.subschemeι = (D.subschemeι ≫ b) ≫ l := by
    apply (cancel_mono w₀).mp
    calc
      _ = e.hom ≫ (D₀.subschemeι ≫ w₀) := Category.assoc _ _ _
      _ = e.hom ≫ (eOld.hom ≫ jL) := congrArg (e.hom ≫ ·) hOld.symm
      _ = (e.hom ≫ eOld.hom) ≫ jL := (Category.assoc _ _ _).symm
      _ = eR.hom ≫ jL := congrArg (· ≫ jL) he
      _ = _ := hNew
  refine ⟨e,hInc,he,fun f hf => ?_⟩
  exact (cancel_mono D₀.subschemeι).mp (hf.trans hInc.symm)

end
end BiranII.NativeCanonicalAttachingOldSeam
