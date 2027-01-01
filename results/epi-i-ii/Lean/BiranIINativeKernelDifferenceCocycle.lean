import BiranIINativeTwoOpenSectionLift
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! A literal mono-exact row sends the differences of local lifts to a
genuine native kernel cocycle on every actual common triple subopen. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open BiranII.NativeTwoOpenSectionLift
open scoped AlgebraicGeometry

namespace BiranII.NativeKernelDifferenceCocycle
universe u v
set_option autoImplicit false
noncomputable section
variable {X : Scheme.{u}}

private theorem mono_app_injective {A B : X.Modules} (f : A ⟶ B) [Mono f] (U : X.Opens) :
    Function.Injective (f.app U) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let _ : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  exact (ModuleCat.mono_iff_injective (T.map f)).mp inferInstance

theorem actual_native_kernel_difference_cocycle
    (S : ShortComplex X.Modules) (hE : S.Exact) [Mono S.f]
    {ι : Type v} (U : ι → X.Opens) (W : X.Opens) (jW : ∀ i, U i ⟶ W)
    (s : Γ(S.X₃,W)) (t : ∀ i, Γ(S.X₂,U i))
    (ht : ∀ i, S.g.app (U i) (t i) = S.X₃.presheaf.map (jW i).op s) :
    ∃ c : ∀ i j, Γ(S.X₁,U i ⊓ U j),
      (∀ i j,
        S.f.app (U i ⊓ U j) (c i j) =
          S.X₂.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (t i) -
          S.X₂.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (t j)) ∧
      ∀ (i j k : ι) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
        S.X₁.presheaf.map (homOfLE (le_inf hi hj)).op (c i j) +
          S.X₁.presheaf.map (homOfLE (le_inf hj hk)).op (c j k) =
        S.X₁.presheaf.map (homOfLE (le_inf hi hk)).op (c i k) := by
  classical
  have hL (i k : ι) :
      ∃ c : Γ(S.X₁,U i ⊓ U k), S.f.app (U i ⊓ U k) c =
        S.X₂.presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (t i) -
        S.X₂.presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (t k) := by
    let V := U i ⊓ U k
    let l : V ⟶ U i := homOfLE inf_le_left
    let r : V ⟶ U k := homOfLE inf_le_right
    apply (native_sections_exact_of_mono_exact S hE V _).mp
    rw [map_sub,EPI.NativeSectionNaturality.app_restrict S.g l (t i),EPI.NativeSectionNaturality.app_restrict S.g r (t k),ht i,ht k,
      EPI.NativeSectionNaturality.restrict_comp S.X₃ l (jW i) s,EPI.NativeSectionNaturality.restrict_comp S.X₃ r (jW k) s]
    have hk : l ≫ jW i = r ≫ jW k := Subsingleton.elim _ _
    rw [hk,sub_self]
  choose c hc using hL
  refine ⟨c,hc,?_⟩
  intro i j k V hi hj hk
  have hRead (a b : ι) (ha : V ≤ U a) (hb : V ≤ U b) :
      S.f.app V (S.X₁.presheaf.map (homOfLE (le_inf ha hb)).op (c a b)) =
        S.X₂.presheaf.map (homOfLE ha).op (t a) -
          S.X₂.presheaf.map (homOfLE hb).op (t b) := by
    let l : V ⟶ U a ⊓ U b := homOfLE (le_inf ha hb)
    let p : U a ⊓ U b ⟶ U a := homOfLE inf_le_left
    let q : U a ⊓ U b ⟶ U b := homOfLE inf_le_right
    change S.f.app V (S.X₁.presheaf.map l.op (c a b)) = _
    rw [EPI.NativeSectionNaturality.app_restrict S.f l (c a b),hc a b,map_sub]
    exact congrArg₂ (· - ·) (EPI.NativeSectionNaturality.restrict_comp S.X₂ l p (t a)) (EPI.NativeSectionNaturality.restrict_comp S.X₂ l q (t b))
  apply mono_app_injective S.f V
  rw [map_add,hRead i j hi hj,hRead j k hj hk,hRead i k hi hk]
  abel

end
end BiranII.NativeKernelDifferenceCocycle
