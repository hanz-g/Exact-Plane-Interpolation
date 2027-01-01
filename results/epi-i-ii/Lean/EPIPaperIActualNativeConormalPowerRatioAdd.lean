import EPIPaperIActualNativeConormalPowerRatio

/-! Additivity of the actual native power ratio. The underlying section restriction is the
literal abelian presheaf morphism between rigid bundled source and target groups. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
universe u
variable {X : Scheme.{u}}

private theorem native_ab_restriction_add (A B : AddCommGrpCat.{u})
    (f : A ⟶ B) (s t : A) : f (s+t) = f s + f t :=
  f.hom'.toAddHom.map_add' s t

theorem actual_native_conormal_power_ratio_add
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n)
    (q r : Γ((M.objTensorPow n).obj,⊤)) :
    native_conormal_power_ratio M z n hn (q+r) =
      native_conormal_power_ratio M z n hn q + native_conormal_power_ratio M z n hn r := by
  let U := M.obj.nonvanishingLocus z
  let Q := (M.objTensorPow n).obj
  let A : AddCommGrpCat.{u} := Q.presheaf.obj (op (⊤ : X.Opens))
  let B : AddCommGrpCat.{u} := Q.presheaf.obj (op U)
  let f : A ⟶ B := Q.presheaf.map U.leTop.op
  have hRes := native_ab_restriction_add A B f (show A from q) (show A from r)
  apply actual_native_conormal_power_ratio_of_frame
  exact (add_smul _ _ _).trans
    ((congrArg₂ (fun q r : B => q+r)
      (actual_native_conormal_power_ratio_spec M z n hn q)
      (actual_native_conormal_power_ratio_spec M z n hn r)).trans hRes.symm)

end
end EPI.NativeConormalRatio
