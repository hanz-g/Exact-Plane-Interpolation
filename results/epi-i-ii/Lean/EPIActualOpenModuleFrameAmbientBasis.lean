import EPIActualOpenModuleFrame

/-! A genuine chart sheaf isomorphism gives a section basis on each
ambient smaller open, via the exact open immersion section isomorphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenModuleFrame
universe u
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
  (e : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
     M.restrict U.ι)

/-- The transported rank-one basis is the image of the actual unit. -/
def ambientBasisSection (W : U.toScheme.Opens) : Γ(M,U.ι ''ᵁ W) :=
  (M.restrictAppIso U.ι W).hom
    (Scheme.Modules.Hom.app (X := U.toScheme) e.hom W (1 : Γ(U.toScheme,W)))

theorem ambientBasisSection_bijective (W : U.toScheme.Opens) :
    Function.Bijective (fun r : Γ(X,U.ι ''ᵁ W) => r • ambientBasisSection M U e W) := by
  let V := U.ι ''ᵁ W
  let R := M.restrict U.ι
  let w := U.ι.appIso W
  let b := M.restrictAppIso U.ι W
  let f := Scheme.Modules.Hom.app (X := U.toScheme) e.hom W
  let z : Γ(R,W) := f (1 : Γ(U.toScheme,W))
  let α : Γ(X,V) → Γ(M,V) := fun r => b.hom (f (w.hom r))
  have hw : Function.Bijective (fun r : Γ(X,V) => w.hom r) :=
    ConcreteCategory.bijective_of_isIso w.hom
  have hf : Function.Bijective f :=
    ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (X := U.toScheme) e.hom W)
  have hb : Function.Bijective (fun t : Γ(R,W) => b.hom t) :=
    ConcreteCategory.bijective_of_isIso b.hom
  have hα : Function.Bijective α := hb.comp (hf.comp hw)
  have he : α = fun r : Γ(X,V) => r • ambientBasisSection M U e W := by
    funext r
    let r' : Γ(U.toScheme,W) := w.hom r
    have h₁ : f r' = r' • z := by
      have hu : r' = r' • (1 : Γ(U.toScheme,W)) := (mul_one r').symm
      exact (congrArg (fun a : Γ(U.toScheme,W) => f a) hu).trans
        (Scheme.Modules.Hom.app_smul (X := U.toScheme) e.hom r' (1 : Γ(U.toScheme,W)))
    have h₂ : b.hom (r' • z) = w.inv r' • b.hom z := rfl
    have h₃ : w.inv r' = r := w.commRingCatIsoToRingEquiv.symm_apply_apply r
    exact (congrArg (fun t : Γ(R,W) => b.hom t) h₁).trans
      (h₂.trans (congrArg (fun a : Γ(X,V) => a • b.hom z) h₃))
  exact (congrArg Function.Bijective he).mp hα

include e in
/-- On every truly smaller ambient open, the real module sections are free
on one section. The image identity uses the original open inclusion. -/
theorem exists_ambient_basis_of_open_frame (V : X.Opens) (hV : V ≤ U) :
    ∃ s : Γ(M,V), Function.Bijective (fun r : Γ(X,V) => r • s) := by
  let W := U.ι ⁻¹ᵁ V
  have hIm : U.ι ''ᵁ W = V :=
    (U.ι.image_preimage_eq_opensRange_inf V).trans
      ((congrArg (fun Z : X.Opens => Z ⊓ V) U.opensRange_ι).trans (inf_eq_right.mpr hV))
  exact (congrArg (fun Z : X.Opens =>
    ∃ s : Γ(M,Z), Function.Bijective (fun r : Γ(X,Z) => r • s)) hIm).mp
      ⟨ambientBasisSection M U e W,ambientBasisSection_bijective M U e W⟩

end EPI.ActualOpenModuleFrame
