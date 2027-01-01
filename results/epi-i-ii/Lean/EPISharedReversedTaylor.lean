import EPISharedTaylorFlag

/-! The determinant with columns f(t+x), x^(u+v-1) h(t+1/x).
The last v rows are listed in reverse order. Row and column weights
make its leading matrix block diagonal, with no genericity condition
on the chosen coordinate. -/

namespace EPIShared.BinaryFlag
noncomputable section
open Matrix Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] {u v n : ℕ}

abbrev Pair (u v : ℕ) := Fin u ⊕ Fin v

def reversedPart (u : ℕ) (p : Fin v → K[X]) : Matrix (Fin u) (Fin v) K[X] :=
  Matrix.of fun i j => hasseDeriv (u+v-1-i.val) (p j)

def paired (p : Fin u → K[X]) (q : Fin v → K[X]) : Matrix (Pair u v) (Pair u v) K[X] :=
  fromBlocks (wronskian p) (reversedPart u q) (reversedPart v p) (wronskian q)

theorem paired_degree (p : Fin u → K[X]) (q : Fin v → K[X])
    (np : ∀ i, p i ≠ 0) (nq : ∀ i, q i ≠ 0)
    (hp : Function.Injective fun i => ((p i).natDegree : K))
    (hq : Function.Injective fun i => ((q i).natDegree : K)) :
    (paired p q).det ≠ 0 ∧
    (∑ i : Fin u, i.val) + (∑ i : Fin v, i.val) + (paired p q).det.natDegree =
      (∑ i, (p i).natDegree) + ∑ i, (q i).natDegree ∧
    (paired p q).det.leadingCoeff = (topFlag p).det * (topFlag q).det := by
  let r : Pair u v → ℕ := Sum.elim (fun i => i.val+v) (fun i => i.val+u)
  let c : Pair u v → ℕ := Sum.elim (fun i => (p i).natDegree+v) (fun i => (q i).natDegree+u)
  let B := fromBlocks (topFlag p) (0 : Matrix (Fin u) (Fin v) K) 0 (topFlag q)
  have hb : B.det = (topFlag p).det * (topFlag q).det :=
    det_fromBlocks_zero₂₁ _ _ _
  have bound (i j : Pair u v) :
      peak (X ^ r i * paired p q i j) (c j) (B i j) := by
    rcases i with i|i <;> rcases j with j|j
    · exact peak_jet (p j) i.val v
    · exact below_jet (q j) (s := u+v-1-i.val) (a := u) (w := i.val+v) (by omega)
    · exact below_jet (p j) (s := v+u-1-i.val) (a := v) (w := i.val+u) (by omega)
    · exact peak_jet (q j) i.val u
  obtain ⟨a,b,l⟩ := weighted_det (paired p q) r c B bound (by
    rw [hb]
    exact mul_ne_zero (topFlag_det p np hp) (topFlag_det q nq hq))
  refine ⟨a,?_,l.trans hb⟩
  simp only [r,c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib] at b
  omega

end
end EPIShared.BinaryFlag
