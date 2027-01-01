import EPIActualNativeDoubleProductImage

/-! An actual same-inclusion double-product comparison reflects
literal ambient section coefficients, without needing a new
regularity proof: the original two inclusion maps are injective
and the given comparison is an isomorphism. -/
noncomputable section
namespace EPI.ActualNativeDoubleProductImage
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularProductPullback EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_double_product_same_insertion_ambient_cancel
    {X : Scheme.{u}} (I J : X.IdealSheafData) (M N : X.Modules)
    (f : N ⟶ M) (e : product J (product I M) ≅ N)
    (he : e.hom≫f=doubleProductι I J M) (U : X.Opens)
    (s : Γ(product J (product I M),U)) (t : Γ(N,U)) (w : Γ(M,U))
    (r c : Γ(X,U))
    (hS : (doubleProductι I J M).app U s=(r*c)•w)
    (hT : f.app U t=c•w) :
    e.hom.app U s=r•t := by
  let B := product J (product I M)
  let P := doubleProductι I J M
  have hinj : Function.Injective (P.app U) :=
    (inclusion_app_injective I M U).comp (inclusion_app_injective J (product I M) U)
  have hMap (x : Γ(N,U)) : P.app U (e.inv.app U x)=f.app U x := by
    have h₁ : f.app U (e.hom.app U (e.inv.app U x))=P.app U (e.inv.app U x) :=
      congrArg (fun m : B ⟶ M => m.app U (e.inv.app U x)) he
    have hx : e.hom.app U (e.inv.app U x)=x :=
      congrArg (fun m : N ⟶ N => m.app U x) e.inv_hom_id
    exact h₁.symm.trans (congrArg (f.app U).hom hx)
  have hf : Function.Injective (f.app U) := by
    intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso (e.inv.app U)).injective
    apply hinj
    exact (hMap x).trans (hxy.trans (hMap y).symm)
  apply hf
  calc
    _ = P.app U s := congrArg (fun m : B ⟶ M => m.app U s) he
    _ = (r*c)•w := hS
    _ = r•f.app U t := (smul_smul r c w).symm.trans (congrArg (r•·) hT.symm)
    _ = _ := (f.app_smul r t).symm

end EPI.ActualNativeDoubleProductImage
