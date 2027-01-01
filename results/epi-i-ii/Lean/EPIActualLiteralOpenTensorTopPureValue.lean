import EPIActualLiteralOpenTensorMiddlePureValue

/-! The existing literal open tensor restriction takes the pure section
on the literal open back to the pure section on its actual ambient
image, and hence preserves pure values in the genuine top equivalences. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualLiteralOpenTensorChain
universe u
variable {X : Scheme.{u}} (U : X.Opens)
private abbrev R (M : X.Modules) := M.restrict U.ι
private abbrev S (M : X.Modules) := (plain U).obj M

theorem actual_literal_open_tensor_inverse_pure_on_image
    (M N : X.Modules) (V : U.toScheme.Opens)
    (s : Γ(R U M,V)) (t : Γ(R U N,V)) :
    (actualLiteralOpenRestrictTensorIso U M N).inv.val.app (op V)
      (pureSection (R U M) (R U N) V s t) =
    (show Γ(R U (siteTensor M N),V) from pureSection M N (U.ι ''ᵁ V) s t) := by
  let eM : R U M ≅ S U M := (coefficientIso U).app M
  let eN : R U N ≅ S U N := (coefficientIso U).app N
  let p := pureSection (R U M) (R U N) V s t
  let s' : Γ(S U M,V) := eM.hom.val.app (op V) s
  let t' : Γ(S U N,V) := eN.hom.val.app (op V) t
  let g₁ : siteTensor (R U M) (R U N) ⟶ siteTensor (R U M) (S U N) :=
    (TauCeti.SheafOfModules.tensorProductCongrRight U.toScheme.sheaf (M := R U M) eN).hom
  let g₂ : siteTensor (R U M) (S U N) ⟶ siteTensor (S U M) (S U N) :=
    (TauCeti.SheafOfModules.tensorProductCongrLeft U.toScheme.sheaf (N := S U N) eM).hom
  let j₁ := (TauCeti.SheafOfModules.tensorProductIso U.toScheme.sheaf (S U M) (S U N)).hom
  let j₂ := (presheafTensorIso U M N).inv
  let j₃ := (sheafificationIso U M N).inv
  let j₄ := ((plain U).mapIso (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N)).inv
  let j₅ := ((coefficientIso U).app (siteTensor M N)).inv
  have h₁ : g₁.val.app (op V) p = pureSection (R U M) (S U N) V s t' :=
    pureSection_tensorCongrRight eN V s t
  have h₂ :
      g₂.val.app (op V) (g₁.val.app (op V) p) =
        pureSection (S U M) (S U N) V s' t' :=
    (congrArg (g₂.val.app (op V)).hom h₁).trans (pureSection_tensorCongrLeft eM V s t')
  have hs : s' = s := coefficientIso_hom_on_section U M V s
  have ht : t' = t := coefficientIso_hom_on_section U N V t
  have h₂' :
      g₂.val.app (op V) (g₁.val.app (op V) p) = pureSection (S U M) (S U N) V s t :=
    h₂.trans (congrArg₂ (pureSection (S U M) (S U N) V) hs ht)
  have hmid :
      j₃.val.app (op V) (j₂.val.app (op V)
        (j₁.val.app (op V) (g₂.val.app (op V) (g₁.val.app (op V) p)))) =
      (show Γ(S U (siteTensor M N),V) from pureSection M N (U.ι ''ᵁ V) s t) :=
    (congrArg (fun x => j₃.val.app (op V) (j₂.val.app (op V) (j₁.val.app (op V) x))) h₂').trans
      (actual_middle_tensor_inverse_pure_section U M N V s t)
  have h₀ := congrArg
    (fun e : R U (siteTensor M N) ≅ siteTensor (R U M) (R U N) => e.inv.val.app (op V) p)
    (actualLiteralOpenRestrictTensorIso_eq_namedChain U M N)
  refine h₀.trans ?_
  change j₅.val.app (op V) (j₄.val.app (op V)
    (j₃.val.app (op V) (j₂.val.app (op V)
      (j₁.val.app (op V) (g₂.val.app (op V) (g₁.val.app (op V) p)))))) = _
  exact (congrArg (fun x => j₅.val.app (op V) (j₄.val.app (op V) x)) hmid).trans
    (coefficientIso_inv_on_section U (siteTensor M N) V (pureSection M N (U.ι ''ᵁ V) s t))

theorem actual_literal_open_tensor_inverse_pure_at_top
    (M N : X.Modules) (s : Γ(R U M,⊤)) (t : Γ(R U N,⊤)) :
    nativeOpenTopLinearEquiv (siteTensor M N) U
      ((actualLiteralOpenRestrictTensorIso U M N).inv.val.app (op ⊤)
        (pureSection (R U M) (R U N) ⊤ s t)) =
    pureSection M N U (nativeOpenTopLinearEquiv M U s) (nativeOpenTopLinearEquiv N U t) := by
  let V := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let k : U ⟶ V := eqToHom U.ι_image_top.symm
  let E := nativeOpenTopLinearEquiv (siteTensor M N) U
  refine (congrArg (fun x : Γ(R U (siteTensor M N),⊤) => E x)
    (actual_literal_open_tensor_inverse_pure_on_image U M N ⊤ s t)).trans ?_
  change (siteTensor M N).presheaf.map k.op (pureSection M N V s t) =
    pureSection M N U (M.presheaf.map k.op s) (N.presheaf.map k.op t)
  exact pureSection_restrict M N k s t

end EPI.ActualLiteralOpenTensorChain
