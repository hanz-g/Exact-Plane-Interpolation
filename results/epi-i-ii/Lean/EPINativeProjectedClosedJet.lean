import EPINativeClosedBundleSectionKernel
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-! Rigid actual short exact coefficient row: the projected closed jet
has a unique ideal-tensor lift, and that lift is realized precisely
when its native base-linear connecting obstruction vanishes. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδBaseLinear
  exact_cohomologyMapBaseLinear_cohomologyδBaseLinear sections_injective)
open scoped AlgebraicGeometry
universe u

def Data
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (A V : X.Modules) (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (a : A ⟶ V) (b : V ⟶ M.obj) (w : a ≫ b = 0)
    (hS : (ShortComplex.mk a b w).ShortExact) : Prop :=
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    let obs : Γ(M.obj ⊗ D.sheaf,⊤) →ₗ[k] Cohomology A 1 :=
      (cohomologyδBaseLinear k X hS 0 1 rfl).comp
        ((cohomologyMapBaseLinear k X i 0).comp
          (cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)).symm.toLinearMap)
    let jet (x : Γ(V,⊤)) :=
      ((Scheme.Modules.pullback D.subschemeι).map b).app ⊤
        (D.subschemeι.pullbackSectionsLE V ⊤ ⊤ D.subschemeι.preimage_top.ge x)
    (∀ x : Γ(V,⊤), jet x = 0 ↔
      ∃! y : Γ(M.obj ⊗ D.sheaf,⊤), i.app ⊤ y = b.app ⊤ x) ∧
    (∀ y : Γ(M.obj ⊗ D.sheaf,⊤), obs y = 0 ↔
      ∃ x : Γ(V,⊤), jet x = 0 ∧ b.app ⊤ x = i.app ⊤ y)

theorem actual_native_projected_closed_jet
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (A V : X.Modules) (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (a : A ⟶ V) (b : V ⟶ M.obj) (w : a ≫ b = 0)
    (hS : (ShortComplex.mk a b w).ShortExact) :
    Data k A V M D a b w hS := by
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let jet (x : Γ(V,⊤)) : Γ((Scheme.Modules.pullback D.subschemeι).obj M.obj,⊤) :=
    ((Scheme.Modules.pullback D.subschemeι).map b).app ⊤
      (D.subschemeι.pullbackSectionsLE V ⊤ ⊤ D.subschemeι.preimage_top.ge x)
  have hProject (x : Γ(V,⊤)) : jet x = 0 ↔
      ∃! y : Γ(M.obj ⊗ D.sheaf,⊤), i.app ⊤ y = b.app ⊤ x := by
    have hJet : jet x = D.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤
        D.subschemeι.preimage_top.ge (b.app ⊤ x) :=
      D.subschemeι.pullbackSectionsLE_naturality V ⊤ ⊤ D.subschemeι.preimage_top.ge b x
    rw [hJet]
    exact EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel
      D E (b.app ⊤ x)
  let B : M.obj ⊗ D.sheaf ⟶ M.obj ⊗ (𝟙_ X.Modules) := M.obj ◁ D.sheafι
  let : Mono B := (D.shortExact_tensor_toPushforwardSubscheme E.obj).mono_f
  let : Mono i := inferInstanceAs (Mono (B ≫ (ρ_ M.obj).hom))
  have hInj : Function.Injective (i.app ⊤) := sections_injective i
  let eV := cohomologyZeroBaseLinearEquiv k X V
  let eM := cohomologyZeroBaseLinearEquiv k X M.obj
  let eTw := cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)
  let i₀ := cohomologyMapBaseLinear k X i 0
  let b₀ := cohomologyMapBaseLinear k X b 0
  let δ : Cohomology M.obj 0 →ₗ[k] Cohomology A 1 :=
    cohomologyδBaseLinear k X hS 0 1 rfl
  let obs : Γ(M.obj ⊗ D.sheaf,⊤) →ₗ[k] Cohomology A 1 :=
    δ.comp (i₀.comp eTw.symm.toLinearMap)
  have hExact : Function.Exact ⇑b₀ ⇑δ :=
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS 0
  have hIRead (y : Γ(M.obj ⊗ D.sheaf,⊤)) :
      eM (i₀ (eTw.symm y)) = i.app ⊤ y := by
    have h := cohomologyZeroBaseLinearEquiv_naturality k X i (eTw.symm y)
    change eM (i₀ (eTw.symm y)) = i.app ⊤ (eTw (eTw.symm y)) at h
    exact h.trans (congrArg (fun z : Γ(M.obj ⊗ D.sheaf,⊤) => i.app ⊤ z)
      (eTw.apply_symm_apply y))
  have hBRead (z : Cohomology V 0) :
      eM (b₀ z) = b.app ⊤ (eV z) :=
    cohomologyZeroBaseLinearEquiv_naturality k X b z
  have hObs (y : Γ(M.obj ⊗ D.sheaf,⊤)) :
      obs y = 0 ↔ ∃ x : Γ(V,⊤), jet x = 0 ∧ b.app ⊤ x = i.app ⊤ y := by
    change δ (i₀ (eTw.symm y)) = 0 ↔ _
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := (hExact (i₀ (eTw.symm y))).mp hy
      let x := eV z
      have hx : b.app ⊤ x = i.app ⊤ y :=
        (hBRead z).symm.trans ((congrArg (fun u : Cohomology M.obj 0 => eM u) hz).trans
          (hIRead y))
      have hx' : jet x = 0 :=
        (hProject x).mpr ⟨y,hx.symm,fun u hu => hInj (hu.trans hx)⟩
      exact ⟨x,hx',hx⟩
    · rintro ⟨x,_,hx⟩
      have hh : eM (b₀ (eV.symm x)) = b.app ⊤ x :=
        (hBRead (eV.symm x)).trans (congrArg (fun z : Γ(V,⊤) => b.app ⊤ z)
          (eV.apply_symm_apply x))
      have hz := eM.injective (hh.trans (hx.trans (hIRead y).symm))
      exact (hExact (i₀ (eTw.symm y))).mpr ⟨eV.symm x,hz⟩
  exact ⟨hProject,hObs⟩

end
end EPI.NativeProjectedClosedJet
