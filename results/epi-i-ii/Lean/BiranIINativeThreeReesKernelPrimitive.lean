import BiranIINativeThreeReesThreeOpenPrimitive
import BiranIINativeKernelDifferenceCocycle
import BiranIINativeThreeOrderedPairGluing

/-! Align the kernel cochain in codimension three with the cocycle and the corrected sections. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

theorem native_res_comp {V W Z : (Xr k).Opens}
    (i : V ⟶ W) (j : W ⟶ Z) (t : Γ(O k,Z)) :
    (O k).presheaf.map i.op ((O k).presheaf.map j.op t) =
      (O k).presheaf.map (i ≫ j).op t :=
  (ConcreteCategory.congr_hom ((O k).presheaf.map_comp j.op i.op) t).symm

private theorem pair_reverse_transport (i j : Fin 3)
    (c : Γ(O k,S k i ⊓ S k j)) (a : Γ(O k,S k i)) (b : Γ(O k,S k j))
    (h : res k (pair_right k i j) b - res k (pair_left k i j) a =
      (O k).presheaf.map (homOfLE (pair_eq k i j).le).op c) :
    (O k).presheaf.map (homOfLE (inf_le_left : S k i ⊓ S k j ≤ S k i)).op (-a) -
      (O k).presheaf.map (homOfLE (inf_le_right : S k i ⊓ S k j ≤ S k j)).op (-b) = c := by
  let l : P k i j ⟶ (S k i ⊓ S k j) := homOfLE (pair_eq k i j).le
  let _ : IsIso l := homOfLE_isIso_of_eq _ (pair_eq k i j)
  apply (ConcreteCategory.bijective_of_isIso ((O k).presheaf.map l.op)).1
  rw [map_sub,native_res_comp,native_res_comp]
  have h₁ : l ≫ homOfLE (inf_le_left : S k i ⊓ S k j ≤ S k i) =
      homOfLE (pair_left k i j) := Subsingleton.elim _ _
  have h₂ : l ≫ homOfLE (inf_le_right : S k i ⊓ S k j ≤ S k j) =
      homOfLE (pair_right k i j) := Subsingleton.elim _ _
  rw [h₁,h₂,map_neg,map_neg]
  calc
    _ = res k (pair_right k i j) b - res k (pair_left k i j) a := by
      unfold res
      abel
    _ = _ := h

theorem native_kernel_primitive
    (c : ∀ i j : Fin 3, Γ(O k,S k i ⊓ S k j))
    (h : ∀ (i j l : Fin 3) (V : (Xr k).Opens)
      (hi : V ≤ S k i) (hj : V ≤ S k j) (hl : V ≤ S k l),
      (O k).presheaf.map (homOfLE (le_inf hi hj)).op (c i j) +
        (O k).presheaf.map (homOfLE (le_inf hj hl)).op (c j l) =
      (O k).presheaf.map (homOfLE (le_inf hi hl)).op (c i l)) :
    ∃ (d : ∀ i : Fin 3, Γ(O k,S k i)),
      ((O k).presheaf.map (homOfLE (inf_le_left : S k 0 ⊓ S k 1 ≤ S k 0)).op (d 0) -
        (O k).presheaf.map (homOfLE (inf_le_right : S k 0 ⊓ S k 1 ≤ S k 1)).op (d 1) = c 0 1) ∧
      ((O k).presheaf.map (homOfLE (inf_le_left : S k 0 ⊓ S k 2 ≤ S k 0)).op (d 0) -
        (O k).presheaf.map (homOfLE (inf_le_right : S k 0 ⊓ S k 2 ≤ S k 2)).op (d 2) = c 0 2) ∧
      ((O k).presheaf.map (homOfLE (inf_le_left : S k 1 ⊓ S k 2 ≤ S k 1)).op (d 1) -
        (O k).presheaf.map (homOfLE (inf_le_right : S k 1 ⊓ S k 2 ≤ S k 2)).op (d 2) = c 1 2) := by
  let s (i j : Fin 3) : Γ(O k,P k i j) :=
    (O k).presheaf.map (homOfLE (pair_eq k i j).le).op (c i j)
  have hRead (i j : Fin 3) : res k (triple_pair k i j) (s i j) =
      (O k).presheaf.map (homOfLE (le_inf (triple_single k i)
        (triple_single k j))).op (c i j) := by
    let l : T k ⟶ P k i j := homOfLE (triple_pair k i j)
    let r : P k i j ⟶ S k i ⊓ S k j := homOfLE (pair_eq k i j).le
    change (O k).presheaf.map l.op ((O k).presheaf.map r.op (c i j)) = _
    have he : l ≫ r = homOfLE (le_inf (triple_single k i)
      (triple_single k j)) := Subsingleton.elim _ _
    rw [native_res_comp,he]
  have hc := h 0 1 2 (T k) (triple_single k 0) (triple_single k 1) (triple_single k 2)
  rw [← hRead 0 1,← hRead 1 2,← hRead 0 2] at hc
  have hs : res k (triple_pair k 1 2) (s 1 2) - res k (triple_pair k 0 2) (s 0 2) +
      res k (triple_pair k 0 1) (s 0 1) = 0 := by
    rw [← hc]
    abel
  obtain ⟨d₀,d₁,d₂,h₀₁,h₀₂,h₁₂⟩ :=
    actual_rees_pair_cocycle_is_native_coboundary k (s 0 1) (s 0 2) (s 1 2) hs
  let d : ∀ i : Fin 3, Γ(O k,S k i) :=
    Fin.cases (motive := fun i : Fin 3 => Γ(O k,S k i)) (-d₀) (fun i =>
      Fin.cases (motive := fun j : Fin 2 => Γ(O k,S k j.succ)) (-d₁) (fun j =>
        Fin.cases (motive := fun l : Fin 1 => Γ(O k,S k l.succ.succ)) (-d₂)
          (fun z : Fin 0 => Fin.elim0 z) j) i)
  exact ⟨d,pair_reverse_transport k 0 1 (c 0 1) d₀ d₁ h₀₁,
    pair_reverse_transport k 0 2 (c 0 2) d₀ d₂ h₀₂,
    pair_reverse_transport k 1 2 (c 1 2) d₁ d₂ h₁₂⟩


end
end BiranII.NativeThreeReesStructureAcyclic
