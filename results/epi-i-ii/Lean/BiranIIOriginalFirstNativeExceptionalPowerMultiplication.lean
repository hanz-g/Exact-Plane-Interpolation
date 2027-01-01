import BiranIIOriginalFirstNativeExceptionalInversePower
import BiranIIOriginalFirstNativeExceptionalTwistingMultiplication

/-! The canonical actual multiplication O(n) → O on the same native
Rees Proj, with exact local structural coefficient at the original pivot. -/
namespace BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open CategoryTheory AlgebraicGeometry HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalInversePower
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

private def powerMulRaw (n : ℕ) :
    Proj.twistingSheaf (grade J) (n : ℤ) ⟶
      Proj.twistingSheaf (grade J) ((n : ℤ) + -(n : ℤ)) where
  val.app U := ModuleCat.ofHom
    (X := (Proj.twistingSheaf (grade J) (n : ℤ)).val.obj U)
    (Y := (Proj.twistingSheaf (grade J) ((n : ℤ) + -(n : ℤ))).val.obj U)
    ((Proj.twistingSheaf.mul (grade J) U.unop (n : ℤ) (-(n : ℤ))).flip
      ((Proj.twistingSheaf (grade J) (-(n : ℤ))).presheaf.map U.unop.leTop.op
        (firstNativeExceptionalInversePower J x hx hJ n)))
  val.naturality _ := rfl

private theorem cast_twist_value {i j : ℤ} (h : i = j)
    (U : (Proj (grade J)).Opens) (s : Γ(Proj.twistingSheaf (grade J) i, U)) (z : U) :
    (((eqToHom (congrArg (Proj.twistingSheaf (grade J)) h)).app U) s).val z = s.val z := by
  subst j
  rfl

def firstNativeExceptionalPowerToStructure (n : ℕ) :
    Proj.twistingSheaf (grade J) (n : ℤ) ⟶ SheafOfModules.unit (Proj (grade J)).ringCatSheaf :=
  (powerMulRaw J x hx hJ n ≫
    eqToHom (congrArg (Proj.twistingSheaf (grade J)) (add_neg_cancel (n : ℤ)))) ≫
      (Proj.unitIsoTwistingSheafZero (grade J)).inv

theorem actual_first_native_exceptional_power_to_structure_value
    (n : ℕ) (U : (Proj (grade J)).Opens)
    (s : Γ(Proj.twistingSheaf (grade J) (n : ℤ), U)) (z : U) :
    (((firstNativeExceptionalPowerToStructure J x hx hJ n).app U s).val z).val =
      s.val z * (((Proj.twistingSheaf (grade J) (-(n : ℤ))).presheaf.map U.leTop.op
        (firstNativeExceptionalInversePower J x hx hJ n)).val z) := by
  let h : (n : ℤ) + -(n : ℤ) = (0 : ℤ) := add_neg_cancel (n : ℤ)
  let y := (powerMulRaw J x hx hJ n).app U s
  let yr := (eqToHom (congrArg (Proj.twistingSheaf (grade J)) h)).app U y
  change ((Scheme.Modules.Hom.app (X := Proj (grade J))
    (Proj.unitIsoTwistingSheafZero (grade J)).inv U yr).val z).val = _
  exact ((congrArg (fun (r : Γ(Proj (grade J), U)) => (r.val z).val)
    (Proj.unitIsoTwistingSheafZero_inv_app_apply U yr)).trans
      (Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val U yr z)).trans
      (cast_twist_value J h U y z)

end
end BiranII.OriginalFirstNativeExceptionalPowerMultiplication
