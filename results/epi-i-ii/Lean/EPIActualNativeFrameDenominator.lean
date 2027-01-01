import EPIActualOpenModuleCompatibleBasis
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Localization.Away.Basic

/-! Elementary localization of sections on one actual affine carrying
a genuine frame. This avoids a general quasi-coherent localization
import and works on the same ring, open, basis and section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFrameDenominator
universe u
variable {X : Scheme.{u}}

theorem exists_pow_smul_eq_restrict_on_framed_affine (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U)
    (e : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅ M.restrict U.ι)
    (r : Γ(X,U)) (s : Γ(M,X.basicOpen r)) :
    ∃ (n : ℕ) (a : Γ(M,U)),
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r)^n • s =
        M.presheaf.map (homOfLE (X.basicOpen_le r)).op a := by
  let V := X.basicOpen r
  let i : V ⟶ U := homOfLE (X.basicOpen_le r)
  let j : U ⟶ U := homOfLE le_rfl
  let w := ambientCompatibleFrameSection M U e
  let wU := M.presheaf.map j.op w
  let wV := M.presheaf.map i.op w
  have hw : M.presheaf.map i.op wU = wV :=
    (ConcreteCategory.congr_hom (M.presheaf.map_comp j.op i.op) w).symm.trans
      (congrArg (fun k : V ⟶ U => M.presheaf.map k.op w) (Subsingleton.elim (i ≫ j) i))
  obtain ⟨b,hb⟩ := (ambientCompatibleFrameSection_bijective M U e V
    (X.basicOpen_le r)).surjective s
  let _ : IsLocalization.Away r Γ(X,X.basicOpen r) := hU.isLocalization_basicOpen r
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (S := Γ(X,X.basicOpen r)) r b
  have hm : (X.presheaf.map i.op r)^n * b = X.presheaf.map i.op a :=
    (mul_comm _ _).trans ha
  refine ⟨n,a • wU,?_⟩
  exact (congrArg (fun y : Γ(M,V) => (X.presheaf.map i.op r)^n • y) hb.symm).trans
    ((mul_smul _ _ wV).symm.trans
      ((congrArg (fun c : Γ(X,V) => c • wV) hm).trans
        ((congrArg (fun y : Γ(M,V) => X.presheaf.map i.op a • y) hw.symm).trans
          (M.map_smul i a wU).symm)))

end EPI.ActualNativeFrameDenominator
