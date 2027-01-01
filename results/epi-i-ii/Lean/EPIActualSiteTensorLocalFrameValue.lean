import EPIActualSiteTensorPureFrameTransport
import EPIActualSiteTensorPureUnitTransport

/-! The local tensor frame obtained from the two genuine degree-one
frames has the actual pure section as its value at one. No open-cover
comparison or ambient geometric hypothesis occurs here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSiteTensorSection
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_local_tensor_frame_value_at_one
    {X : Scheme.{u}} {M N : X.Modules} (e : O X ≅ M) (f : O X ≅ N) :
    ((TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf (O X)).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := O X) e ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) f).hom.val.app (op ⊤) (1 : Γ(X,⊤)) =
    pureSection M N ⊤ (e.hom.val.app (op ⊤) (1 : Γ(X,⊤))) (f.hom.val.app (op ⊤) (1 : Γ(X,⊤))) := by
  let L := TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf (O X)
  let g := TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := O X) e
  let k := TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) f
  let o : Γ(O X,⊤) := (1 : Γ(X,⊤))
  let τ := pureSection (O X) (O X) ⊤ o o
  have h₁ : L.hom.val.app (op ⊤) τ = o :=
    (pureSection_tensorUnitIsoLeft (O X) ⊤ 1 o).trans (one_smul _ o)
  have h₀ : L.inv.val.app (op ⊤) o = τ := by
    have hc := congrArg
      (fun n : siteTensor (O X) (O X) ⟶ siteTensor (O X) (O X) => n.app ⊤ τ) L.hom_inv_id
    change L.inv.val.app (op ⊤) (L.hom.val.app (op ⊤) τ) = τ at hc
    exact (congrArg (L.inv.val.app (op ⊤)).hom h₁.symm).trans hc
  have hg : g.hom.val.app (op ⊤) τ = pureSection M (O X) ⊤ (e.hom.val.app (op ⊤) o) o :=
    pureSection_tensorCongrLeft e ⊤ o o
  have hk := pureSection_tensorCongrRight f ⊤ (e.hom.val.app (op ⊤) o) o
  change k.hom.val.app (op ⊤) (g.hom.val.app (op ⊤) (L.inv.val.app (op ⊤) o)) = _
  exact (congrArg (fun z => k.hom.val.app (op ⊤) (g.hom.val.app (op ⊤) z)) h₀).trans
    ((congrArg (k.hom.val.app (op ⊤)).hom hg).trans hk)

end EPI.ActualSiteTensorSection
