import EPIActualNativeFrameCommonRefinement
/-! Transfer reverse and diagonal model frame scalars to the genuine
target frames on the identical physical scheme. -/
noncomputable section
namespace EPI.ActualOpenDualFrame
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_reverse_frame_scalar_from_model
    {X : Scheme.{u}} {M N : X.Modules}
    (e₀ e₁ : O X ≅ M) (m₀ m₁ : O X ≅ N) (a b : Γ(X,⊤))
    (h : e₁.hom=(O X).globalSectionsSmul a≫e₀.hom)
    (hf : m₁.hom=(O X).globalSectionsSmul a≫m₀.hom)
    (hr : m₀.hom=(O X).globalSectionsSmul b≫m₁.hom) :
    e₀.hom=(O X).globalSectionsSmul b≫e₁.hom := by
  let A := (O X).globalSectionsSmul a
  let B := (O X).globalSectionsSmul b
  have hBA : B≫A=𝟙 (O X) := by
    apply (cancel_mono m₀.hom).mp
    calc
      (B≫A)≫m₀.hom = B≫(A≫m₀.hom) := Category.assoc _ _ _
      _ = B≫m₁.hom := congrArg (B≫·) hf.symm
      _ = m₀.hom := hr.symm
      _ = 𝟙 (O X)≫m₀.hom := (Category.id_comp _).symm
  calc
    e₀.hom = 𝟙 (O X)≫e₀.hom := (Category.id_comp _).symm
    _ = (B≫A)≫e₀.hom := congrArg (·≫e₀.hom) hBA.symm
    _ = B≫(A≫e₀.hom) := Category.assoc _ _ _
    _ = B≫e₁.hom := congrArg (B≫·) h.symm

theorem actual_native_diagonal_frame_scalar_from_model
    {X : Scheme.{u}} {M N : X.Modules} (e : O X ≅ M) (m : O X ≅ N) (a : Γ(X,⊤))
    (h : m.hom=(O X).globalSectionsSmul a≫m.hom) :
    e.hom=(O X).globalSectionsSmul a≫e.hom := by
  have hA : (O X).globalSectionsSmul a=𝟙 (O X) := by
    apply (cancel_mono m.hom).mp
    exact h.symm.trans (Category.id_comp _).symm
  rw [hA,Category.id_comp]
end EPI.ActualOpenDualFrame
