import EPIActualIdealRegularAffineFrame

/-! Extend a genuine regular ideal frame from affine test opens to every
subopen by separatedness and gluing. No named Cartier or tensor provider
is needed for this statement. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualIdealRegularFrame
universe u
noncomputable section
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : Γ(X,U.val))
    (hIa : I.ideal U = Ideal.span (Set.singleton a))

def scalarMulFrame (V : X.Opens) (hVU : V ≤ U.val) (r : Γ(X,V)) : Γ(I.sheaf,V) :=
  r • I.sheaf.presheaf.map (homOfLE hVU).op (generatorSection I U a hIa)

private theorem scalarMulFrame_restrict {W V : X.Opens} (hWV : W ≤ V)
    (hVU : V ≤ U.val) (r : Γ(X,V)) :
    I.sheaf.presheaf.map (homOfLE hWV).op (scalarMulFrame I U a hIa V hVU r) =
      scalarMulFrame I U a hIa W (hWV.trans hVU) (X.presheaf.map (homOfLE hWV).op r) := by
  unfold scalarMulFrame
  rw [I.sheaf.map_smul (homOfLE hWV)]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

variable (ha : IsSMulRegular Γ(X,U.val) a)

include ha

private theorem scalarMulFrame_injective (V : X.Opens) (hVU : V ≤ U.val) :
    Function.Injective (scalarMulFrame I U a hIa V hVU) := by
  intro r₁ r₂ hr
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨W,hW,hxW,hWV⟩ := exists_isAffineOpen_mem_and_subset hx
  let B : X.affineOpens := ⟨W,hW⟩
  refine ⟨W,hWV,hxW,(scalar_mul_generator_bijective_on_affine
    I U B (hWV.trans hVU) a ha hIa).1 ?_⟩
  exact (scalarMulFrame_restrict I U a hIa hWV hVU r₁).symm.trans
    ((congrArg (I.sheaf.presheaf.map (homOfLE hWV).op) hr).trans
      (scalarMulFrame_restrict I U a hIa hWV hVU r₂))

theorem scalar_mul_generator_bijective_on_subopen (V : X.Opens) (hVU : V ≤ U.val) :
    Function.Bijective (scalarMulFrame I U a hIa V hVU) := by
  classical
  refine ⟨scalarMulFrame_injective I U a hIa ha V hVU,?_⟩
  intro s
  let J := {W : X.affineOpens // W.val ≤ V}
  have hCover : V ≤ ⨆ W : J, W.val.val := by
    intro x hx
    obtain ⟨W,hW,hxW,hWV⟩ := exists_isAffineOpen_mem_and_subset hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨W,hW⟩,hWV⟩,hxW⟩
  have hAff (W : J) : ∃ r : Γ(X,W.val.val),
      scalarMulFrame I U a hIa W.val.val (W.property.trans hVU) r =
        I.sheaf.presheaf.map (homOfLE W.property).op s :=
    (scalar_mul_generator_bijective_on_affine I U W.val (W.property.trans hVU) a ha hIa).2 _
  choose r hr using hAff
  obtain ⟨r',hr',_⟩ : ∃! t : Γ(X,V), ∀ W : J,
      X.presheaf.map (homOfLE W.property).op t = r W :=
    X.sheaf.existsUnique_gluing' (fun W : J => W.val.val) V
      (fun W => homOfLE W.property) hCover r fun W₁ W₂ => by
        let B := W₁.val.val ⊓ W₂.val.val
        let l : B ≤ W₁.val.val := inf_le_left
        let h : B ≤ W₂.val.val := inf_le_right
        let h₁ : W₁.val.val ≤ U.val := W₁.property.trans hVU
        let h₂ : W₂.val.val ≤ U.val := W₂.property.trans hVU
        apply scalarMulFrame_injective I U a hIa ha B (l.trans h₁)
        have hh₁ := (scalarMulFrame_restrict I U a hIa l h₁ (r W₁)).symm.trans
          (congrArg (I.sheaf.presheaf.map (homOfLE l).op) (hr W₁))
        have hh₂ := (scalarMulFrame_restrict I U a hIa h h₂ (r W₂)).symm.trans
          (congrArg (I.sheaf.presheaf.map (homOfLE h).op) (hr W₂))
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at hh₁ hh₂
        exact hh₁.trans hh₂.symm
  refine ⟨r',I.sheafι_app_injective V ?_⟩
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨W,hW,hxW,hWV⟩ := exists_isAffineOpen_mem_and_subset hx
  let B : J := ⟨⟨W,hW⟩,hWV⟩
  refine ⟨W,hWV,hxW,?_⟩
  have he := scalarMulFrame_restrict I U a hIa hWV hVU r'
  have hrB := congrArg (scalarMulFrame I U a hIa W (hWV.trans hVU)) (hr' B)
  have hLoc := he.trans (hrB.trans (hr B))
  have hRead := congrArg (fun t : Γ(I.sheaf,W) =>
    (show Γ(X,W) from Scheme.Modules.Hom.app (X := X) I.sheafι W t)) hLoc
  simpa only [I.sheafι_app_map] using hRead

end
end EPI.ActualIdealRegularFrame
