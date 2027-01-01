import BiranIINativeFlatAffineAcyclicChartPacket
import BiranIINativeNoetherianAffineTildeAcyclic
import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual off-center affine refinement witness: the affine base itself
pulls back through the real Cartesian off-center chart. -/
namespace BiranII.NativeFlatAffineAcyclicChartPacket
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeNoetherianAffineTildeAcyclic
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_off_affine_acyclic_packet
    {T S : Scheme.{u}} [IsLocallyNoetherian S] (p : T ⟶ S) (W : S.Opens)
    (off : W.toScheme ⟶ T) (H : IsPullback (𝟙 W.toScheme) off W.ι p)
    (V : S.affineOpens) (hV : V.val ≤ W) : Packet p V := by
  let Z : Scheme.{u} := Spec Γ(S,V.val)
  let a : Z ⟶ W.toScheme := V.property.isoSpec.inv ≫ S.homOfLE hV
  let q : Z ⟶ Spec Γ(S,V.val) := 𝟙 Z
  let j : Z ⟶ T := a ≫ off
  have HA : IsPullback q a a (𝟙 W.toScheme) := IsPullback.of_id_fst
  have ha : a ≫ W.ι = V.property.fromSpec := by
    change (V.property.isoSpec.inv ≫ S.homOfLE hV) ≫ W.ι = _
    rw [Category.assoc,Scheme.homOfLE_ι,V.property.isoSpec_inv_ι]
  have HB : IsPullback q j (a ≫ W.ι) p := HA.paste_vert H
  have HC : IsPullback q j V.property.fromSpec p :=
    Eq.mp (congrArg (fun f => IsPullback q j f p) ha) HB
  have hq : IsIso q.appTop := by
    change IsIso (Scheme.Hom.appTop (𝟙 (Spec Γ(S,V.val))))
    rw [Scheme.Hom.id_appTop]
    infer_instance
  have hZ : ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1)) := by
    intro n
    let _ : IsNoetherianRing Γ(S,V.val) := IsLocallyNoetherian.component_noetherian V
    exact actual_native_noetherian_spec_unit_succ_zero (R := Γ(S,V.val)) n
  exact ⟨Z,q,j,HC,hq,hZ⟩

end
end BiranII.NativeFlatAffineAcyclicChartPacket
