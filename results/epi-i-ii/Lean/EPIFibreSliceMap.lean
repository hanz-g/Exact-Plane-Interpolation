import EPIFibreReductionTwist

/-! Build the comparison of reduction rows from a map of the ambient
line bundles and the equations of a scalar slice. In particular we
do not require exactness on the left after base change. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X Y : Scheme.{u}} {ι : Type v} (f : Y ⟶ X)
  {A B : X.Modules} {M : Y.Modules}
  (D : ExtRow A B) (E : ExtRow M M) (m : (pullback f).obj D.E ⟶ E.E)

theorem extend_row (z : (pullback f).map D.i ≫ m ≫ E.p = 0) :
    ∃ φ : D.sc.map (pullback f) ⟶ E.sc, φ.τ₂ = m := by
  have e := D.short.exact.map_of_epi_of_preservesCokernel (pullback f) D.short.epi_g inferInstance
  have ep : Epi (D.sc.map (pullback f)).g := inferInstanceAs (Epi ((pullback f).map D.p))
  obtain ⟨l,hl⟩ := Limits.KernelFork.IsLimit.lift' E.short.fIsKernel
    ((pullback f).map D.i ≫ m) ((Category.assoc _ _ _).trans z)
  obtain ⟨r,hr⟩ := Limits.CokernelCofork.IsColimit.desc' e.gIsCokernel (m ≫ E.p) z
  exact ⟨ShortComplex.homMk l m r hl hr.symm,rfl⟩

theorem extend_parameter (s : ι → Γ(X,⊤)) (d : ι → (D.E ⟶ A))
    (joint : Generates d) (hd : ∀ j, d j ≫ D.i = globalSectionsSmul D.E (s j))
    {ε : Γ(Y,⊤)} {c : ι → Γ(Y,⊤)}
    (he : globalSectionsSmul E.E ε = E.p ≫ E.i)
    (hs : ∀ j, f.appTop (s j) = c j * ε) :
    ∃ φ : D.sc.map (pullback f) ⟶ E.sc, φ.τ₂ = m := by
  apply extend_row
  apply Generates.restrict f joint
  intro j
  change (pullback f).map (d j) ≫ (pullback f).map D.i ≫ m ≫ E.p = _
  rw [← Functor.map_comp_assoc,hd,pullback_map_globalSectionsSmul,hs,
    globalSectionsSmul_naturality_assoc,globalSectionsSmul_mul,he]
  simp only [Category.assoc]
  rw [globalSectionsSmul_naturality E.p,← Category.assoc E.i,E.w]
  simp only [Limits.zero_comp,Limits.comp_zero]

end
end EPI.ExtRow
