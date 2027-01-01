import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! Paper I §13.3: the global-section kernel comparison for the
one-twist marking. This only consumes a specified kernel fork on the
same scheme and same module sheaves. It does not assert that the
actual central-fibre fork or the global marked family already exists. -/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u

namespace EPIPaperISexticProj

section GlobalKernel
variable {X : Scheme.{u}} {A M N : X.Modules}

/-- The exact global-section preimage of zero for a given kernel
diagram, obtained representably from the structure-sheaf unit.
No global-section surjectivity is asserted. -/
theorem originalCobleGlobalSections_kernel
    (f : A ⟶ M) (g : M ⟶ N) (fg : f ≫ g = 0)
    (hlim : IsLimit (KernelFork.ofι f fg)) (s : Γ(M, ⊤)) :
    g.app ⊤ s = 0 ↔ ∃ t : Γ(A, ⊤), f.app ⊤ t = s := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  constructor
  · intro hs
    let k : O ⟶ M := M.unitHomEquivTop.symm s
    have hks : M.unitHomEquivTop k = s := Equiv.apply_symm_apply _ _
    have hk : k ≫ g = 0 := by
      apply N.unitHomEquivTop.injective
      have hc : N.unitHomEquivTop (k ≫ g) = g.app ⊤ (M.unitHomEquivTop k) :=
        Scheme.Modules.unitHomEquivTop_comp M k g
      exact hc.trans ((congrArg (fun z : Γ(M, ⊤) => g.app ⊤ z) hks).trans
        (hs.trans (Scheme.Modules.unitHomEquivTop_zero N).symm))
    obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' hlim k hk
    have hl' : l ≫ f = k := by
      simpa only [KernelFork.ι_ofι] using hl
    refine ⟨A.unitHomEquivTop l, ?_⟩
    exact (Scheme.Modules.unitHomEquivTop_comp A l f).symm.trans
      ((congrArg M.unitHomEquivTop hl').trans hks)
  · rintro ⟨t,ht⟩
    let l : O ⟶ A := A.unitHomEquivTop.symm t
    have hlt : A.unitHomEquivTop l = t := Equiv.apply_symm_apply _ _
    have hl : (l ≫ f) ≫ g = 0 := by rw [Category.assoc,fg,comp_zero]
    have he₁ : M.unitHomEquivTop (l ≫ f) = s :=
      (Scheme.Modules.unitHomEquivTop_comp A l f).trans
        ((congrArg (fun z : Γ(A, ⊤) => f.app ⊤ z) hlt).trans ht)
    have he₂ : N.unitHomEquivTop ((l ≫ f) ≫ g) = g.app ⊤ s :=
      (Scheme.Modules.unitHomEquivTop_comp M (l ≫ f) g).trans
        (congrArg (fun z : Γ(M, ⊤) => g.app ⊤ z) he₁)
    exact he₂.symm.trans ((congrArg N.unitHomEquivTop hl).trans
      (Scheme.Modules.unitHomEquivTop_zero N))

end GlobalKernel

section Tau
variable (R : Type u) [CommRing R]
variable {X : Scheme.{u}} [X.Over (Spec (.of R))]
variable (L : X.Modules)

/-- Multiplication by the base parameter on the given original sheaf:
its image is pulled back along the structure morphism, not chosen on X. -/
def originalCobleParameterOnSheaf (τ : R) : L ⟶ L :=
  L.globalSectionsSmul (baseRingToGlobalSections R X τ)

theorem originalCobleParameterOnSheaf_top (τ : R) (s : Γ(L, ⊤)) :
    (originalCobleParameterOnSheaf R L τ).app ⊤ s = τ • s :=
  (Scheme.Modules.globalSectionsSmul_app_top_apply L (baseRingToGlobalSections R X τ) s).trans
    (Scheme.Modules.base_smul_globalSections R (X := X) L τ s).symm

/-- Kernel on the actual top open for a specified central restriction.
The hypothesis is the geometric kernel fork, not an assumption about
surjectivity or injectivity of global sections. -/
theorem originalCobleSpecialization_global_kernel (τ : R) {N : X.Modules}
    (ρ : L ⟶ N) (hτ : originalCobleParameterOnSheaf R L τ ≫ ρ = 0)
    (hk : IsLimit (KernelFork.ofι (originalCobleParameterOnSheaf R L τ) hτ))
    (s : Γ(L, ⊤)) :
    ρ.app ⊤ s = 0 ↔ ∃ t : Γ(L, ⊤), τ • t = s := by
  simpa only [originalCobleParameterOnSheaf_top] using
    originalCobleGlobalSections_kernel (originalCobleParameterOnSheaf R L τ) ρ hτ hk s

end Tau
end EPIPaperISexticProj
