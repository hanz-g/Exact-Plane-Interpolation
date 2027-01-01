import EPISharedReversedTaylor
import EPISharedPolynomialPivots
import BiranIIPosition

/-! One fixed family in any given coordinate. Its action in the chart
x=z-t is x^j f(t+1/x), so the reversed Taylor determinant is precisely
a determinant for the sum of two subspaces. -/
namespace BiranII.BinaryTest
open EPIShared.BinaryFlag Matrix Polynomial Module
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {u v n : ℕ}

def twist (n : ℕ) (t : K) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  ((shift t n).trans (flipLine K n)).trans (shift t n).symm

theorem shifted (t : K) (x : Fin n → K) (i : Fin n) :
    shift t n (twist n t x) i = shift t n x i.rev := by
  change shift t n ((shift t n).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem twice (t : K) (x : Fin n → K) : twist n t (twist n t x) = x := by
  apply (shift t n).injective
  funext i
  rw [shifted, shifted, Fin.rev_rev]

def rows (h : u+v = n) : Pair u v → Fin n :=
  Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => (⟨i.val,by omega⟩ : Fin n).rev)

theorem sum_rank (t : K) {U V : Submodule K (Fin n → K)}
    (a : Fin u → Fin n → K) (b : Fin v → Fin n → K)
    (ha : ∀ i, a i ∈ U) (hb : ∀ i, b i ∈ V)
    (h : u+v = n)
    (ne : ¬ (paired (polynomialChart K n ∘ a) (polynomialChart K n ∘ b)).det.IsRoot t) :
    n ≤ finrank K (U ⊔ V.map (twist n t).toLinearMap : Submodule K (Fin n → K)) := by
  let A := paired (polynomialChart K n ∘ a) (polynomialChart K n ∘ b)
  let e := rows h
  let L : (Fin n → K) →ₗ[K] (Pair u v → K) :=
    LinearMap.pi fun i => (LinearMap.proj (e i)).comp (shift t n).toLinearMap
  let f : Pair u v → Fin n → K := Sum.elim a (fun j => twist n t (b j))
  have idc : L ∘ f = ((evalRingHom t).mapMatrix A).col := by
    funext j i
    change shift t n (f j) (rows h i) = (A i j).eval t
    rcases i with i|i <;> rcases j with j|j
    · exact (shift_coeff t (a j) ⟨i.val,by omega⟩).trans (taylor_coeff _ _ _)
    · change shift t n (twist n t (b j)) (⟨i.val,by omega⟩ : Fin n) = _
      rw [shifted, shift_coeff, taylor_coeff]
      simp [A,paired,reversedPart,Fin.val_rev,h, show n-1-i.val=n-(i.val+1) by omega]
    · change shift t n (a j) (⟨i.val,by omega⟩ : Fin n).rev = _
      rw [shift_coeff, taylor_coeff]
      simp [A,paired,reversedPart,Fin.val_rev,show v+u=n by omega, show n-1-i.val=n-(i.val+1) by omega]
    · change shift t n (twist n t (b j)) (⟨i.val,by omega⟩ : Fin n).rev = _
      rw [shifted,Fin.rev_rev,shift_coeff,taylor_coeff]
      rfl
  have li : LinearIndependent K f := by
    apply LinearIndependent.of_comp L
    rw [idc]
    apply Matrix.linearIndependent_cols_of_det_ne_zero
    rw [← RingHom.map_det]
    exact ne
  let S := U ⊔ V.map (twist n t).toLinearMap
  have mem (j) : f j ∈ S := by
    rcases j with j|j
    · exact Submodule.mem_sup_left (ha j)
    · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨b j,hb j,rfl⟩)
  let w : Pair u v → S := fun j => ⟨f j, mem j⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp S.subtype li
  simpa only [Pair, Fintype.card_sum, Fintype.card_fin, h] using hw.fintype_card_le_finrank

end
end BiranII.BinaryTest
