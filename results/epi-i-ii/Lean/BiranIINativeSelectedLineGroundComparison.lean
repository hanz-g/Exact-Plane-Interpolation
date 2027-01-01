import BiranIINativeSelectedProjectionUniqueness

/-! The two true line-factor arrows into the same labelled prebase
exceptional surface agree after the original ambient readbacks. The
comparison is done on the selected E_i via the real off-centre arm. -/
namespace BiranII.NativeSelectedLineGroundComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeSelectedProjectionUniqueness
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_selected_line_ambient_readback
    {B B₀ E V X T Z : Scheme.{u}}
    (gB : B ⟶ B₀) (p : B ⟶ E) (e : E ⟶ V) (b : B₀ ⟶ V)
    (q : B₀ ⟶ X) (v : V ⟶ X) (c : X ⟶ Z)
    (l : V ⟶ T) (j : T ⟶ Z)
    (hS : gB ≫ b = p ≫ e) (hV : q = b ≫ v)
    (hRead : q ≫ c = (b ≫ l) ≫ j) :
    (p ≫ (e ≫ l)) ≫ j = (p ≫ (e ≫ v)) ≫ c := by
  calc
    (p ≫ (e ≫ l)) ≫ j = (gB ≫ b) ≫ (l ≫ j) := by
      rw [hS]
      simp only [Category.assoc]
    _ = gB ≫ ((b ≫ l) ≫ j) := by simp only [Category.assoc]
    _ = gB ≫ (q ≫ c) := congrArg (gB ≫ ·) hRead.symm
    _ = (p ≫ (e ≫ v)) ≫ c := by
      rw [hV]
      simp only [← Category.assoc]
      rw [hS]

theorem actual_native_selected_line_same_ground
    {B E V X T Z P S : Scheme.{u}} [IsIntegral E] [T.IsSeparated]
    (p : B ⟶ E) (W : E.Opens) (off : W.toScheme ⟶ B)
    (hW : (W : Set ↥E).Nonempty) (hOff : off ≫ p = W.ι)
    (e : E ⟶ V) (v : V ⟶ X) (c : X ⟶ Z)
    (old can : V ⟶ T) (j : T ⟶ Z) [Mono j]
    (hOld : (p ≫ (e ≫ old)) ≫ j = (p ≫ (e ≫ v)) ≫ c)
    (hCan : can ≫ j = v ≫ c)
    (r : T ⟶ S) (rE : E ⟶ S)
    (hIso : IsIso (e ≫ can)) (hGround : (e ≫ can) ≫ r = rE)
    (a : T ≅ P) (rP : P ⟶ S) (ha : a.hom ≫ rP = r) :
    let w := (e ≫ old) ≫ a.hom
    IsIso w ∧ w ≫ rP = rE := by
  intro w
  have hCan' : (p ≫ (e ≫ can)) ≫ j = (p ≫ (e ≫ v)) ≫ c := by
    simp only [Category.assoc,hCan]
  have hEq : e ≫ old = e ≫ can :=
    actual_native_same_projection_of_off_arm p W off hW hOff (e ≫ old) (e ≫ can) j
      (hOld.trans hCan'.symm)
  have hW' : w = (e ≫ can) ≫ a.hom := congrArg (· ≫ a.hom) hEq
  refine ⟨?_,?_⟩
  · let _ : IsIso (e ≫ can) := hIso
    rw [hW']
    infer_instance
  · rw [hW',Category.assoc,ha,hGround]

end
end BiranII.NativeSelectedLineGroundComparison
