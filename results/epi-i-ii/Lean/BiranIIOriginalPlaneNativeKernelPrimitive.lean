import BiranIIOriginalPlaneActualCechPrimitive

/-! The actual signed three-open Laurent primitive is read on literal
intersection opens of the same projective twisting sheaf. This converts
the native kernel cocycle (left lift minus right lift) into three
actual correction sections with the left-minus-right sign. -/
namespace BiranII.OriginalPlaneNativeKernelPrimitive
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.OriginalPlaneActualCechPrimitive
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [CommRing k]

private theorem actual_pair_eq (i j : Fin 3) :
    P k i j = S k i ⊓ S k j := original_pair_open k i j

private theorem res_comp (D : ℤ) {U V W : (Proj (planeGrading k)).Opens}
    (i : U ⟶ V) (j : V ⟶ W) (t : Γ(O k D,W)) :
    (O k D).presheaf.map i.op ((O k D).presheaf.map j.op t) =
      (O k D).presheaf.map (i ≫ j).op t :=
  (ConcreteCategory.congr_hom ((O k D).presheaf.map_comp j.op i.op) t).symm

private theorem pair_reverse_transport (D : ℤ) (i j : Fin 3)
    (c : Γ(O k D,S k i ⊓ S k j)) (a : Γ(O k D,S k i)) (b : Γ(O k D,S k j))
    (h : originalPlaneRes k D (actual_pair_open_right k i j) b -
      originalPlaneRes k D (actual_pair_open_left k i j) a =
      (O k D).presheaf.map (homOfLE (actual_pair_eq k i j).le).op c) :
    (O k D).presheaf.map (homOfLE (inf_le_left : S k i ⊓ S k j ≤ S k i)).op (-a) -
      (O k D).presheaf.map (homOfLE (inf_le_right : S k i ⊓ S k j ≤ S k j)).op (-b) = c := by
  let l : P k i j ⟶ (S k i ⊓ S k j) := homOfLE (actual_pair_eq k i j).le
  let _ : IsIso l := homOfLE_isIso_of_eq _ (actual_pair_eq k i j)
  apply (ConcreteCategory.bijective_of_isIso ((O k D).presheaf.map l.op)).1
  rw [map_sub,res_comp,res_comp]
  have h₁ : l ≫ homOfLE (inf_le_left : S k i ⊓ S k j ≤ S k i) =
      homOfLE (actual_pair_open_left k i j) := Subsingleton.elim _ _
  have h₂ : l ≫ homOfLE (inf_le_right : S k i ⊓ S k j ≤ S k j) =
      homOfLE (actual_pair_open_right k i j) := Subsingleton.elim _ _
  rw [h₁,h₂,map_neg,map_neg]
  calc
    _ = (O k D).presheaf.map (homOfLE (actual_pair_open_right k i j)).op b -
        (O k D).presheaf.map (homOfLE (actual_pair_open_left k i j)).op a := by abel
    _ = _ := h

theorem actual_original_plane_native_kernel_primitive (D : ℤ)
    (c : ∀ i j : Fin 3, Γ(O k D,S k i ⊓ S k j))
    (h : ∀ (i j l : Fin 3) (V : (Proj (planeGrading k)).Opens)
      (hi : V ≤ S k i) (hj : V ≤ S k j) (hl : V ≤ S k l),
      (O k D).presheaf.map (homOfLE (le_inf hi hj)).op (c i j) +
        (O k D).presheaf.map (homOfLE (le_inf hj hl)).op (c j l) =
      (O k D).presheaf.map (homOfLE (le_inf hi hl)).op (c i l)) :
    ∃ (d : ∀ i : Fin 3, Γ(O k D,S k i)),
      ((O k D).presheaf.map (homOfLE (inf_le_left : S k 0 ⊓ S k 1 ≤ S k 0)).op (d 0) -
        (O k D).presheaf.map (homOfLE (inf_le_right : S k 0 ⊓ S k 1 ≤ S k 1)).op (d 1) = c 0 1) ∧
      ((O k D).presheaf.map (homOfLE (inf_le_left : S k 0 ⊓ S k 2 ≤ S k 0)).op (d 0) -
        (O k D).presheaf.map (homOfLE (inf_le_right : S k 0 ⊓ S k 2 ≤ S k 2)).op (d 2) = c 0 2) ∧
      ((O k D).presheaf.map (homOfLE (inf_le_left : S k 1 ⊓ S k 2 ≤ S k 1)).op (d 1) -
        (O k D).presheaf.map (homOfLE (inf_le_right : S k 1 ⊓ S k 2 ≤ S k 2)).op (d 2) = c 1 2) := by
  let s (i j : Fin 3) : Γ(O k D,P k i j) :=
    (O k D).presheaf.map (homOfLE (actual_pair_eq k i j).le).op (c i j)
  have hRead (i j : Fin 3) : originalPlaneRes k D (actual_triple_open_pair k i j) (s i j) =
      (O k D).presheaf.map (homOfLE (le_inf (actual_triple_open_single k i)
        (actual_triple_open_single k j))).op (c i j) := by
    let l : T k ⟶ P k i j := homOfLE (actual_triple_open_pair k i j)
    let r : P k i j ⟶ S k i ⊓ S k j := homOfLE (actual_pair_eq k i j).le
    change (O k D).presheaf.map l.op ((O k D).presheaf.map r.op (c i j)) = _
    have he : l ≫ r = homOfLE (le_inf (actual_triple_open_single k i)
      (actual_triple_open_single k j)) := Subsingleton.elim _ _
    rw [res_comp,he]
  have hc := h 0 1 2 (T k) (actual_triple_open_single k 0)
    (actual_triple_open_single k 1) (actual_triple_open_single k 2)
  rw [← hRead 0 1, ← hRead 1 2, ← hRead 0 2] at hc
  have hs : originalPlaneRes k D (actual_triple_open_pair k 1 2) (s 1 2) -
      originalPlaneRes k D (actual_triple_open_pair k 0 2) (s 0 2) +
      originalPlaneRes k D (actual_triple_open_pair k 0 1) (s 0 1) = 0 := by
    rw [← hc]
    abel
  obtain ⟨d₀,d₁,d₂,h₀₁,h₀₂,h₁₂⟩ :=
    actual_original_plane_O_cocycle_is_native_coboundary k D (s 0 1) (s 0 2) (s 1 2) hs
  let d : ∀ i : Fin 3, Γ(O k D,S k i) :=
    Fin.cases (motive := fun i : Fin 3 => Γ(O k D,S k i)) (-d₀) (fun i =>
      Fin.cases (motive := fun j : Fin 2 => Γ(O k D,S k j.succ)) (-d₁) (fun j =>
        Fin.cases (motive := fun l : Fin 1 => Γ(O k D,S k l.succ.succ)) (-d₂)
          (fun z : Fin 0 => Fin.elim0 z) j) i)
  refine ⟨d,?_,?_,?_⟩
  · exact pair_reverse_transport k D 0 1 (c 0 1) d₀ d₁ h₀₁
  · exact pair_reverse_transport k D 0 2 (c 0 2) d₀ d₂ h₀₂
  · exact pair_reverse_transport k D 1 2 (c 1 2) d₁ d₂ h₁₂

end
end BiranII.OriginalPlaneNativeKernelPrimitive
