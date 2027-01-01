import EPIPaperICommonInterpolationPrimitive
import Mathlib.Algebra.Polynomial.Reverse

/-! I, §7.5. Simultaneous nonvanishing on both charts of the rational normalization with any prescribed third jet and compatible values at four branches. Both degrees may start at seven. -/

namespace EPI.FastChain.Interpolation
noncomputable section
set_option autoImplicit false
open Polynomial UniqueFactorizationMonoid
universe u
variable {K : Type u} [Field K] {a b m f g : K[X]} {d e : ℕ}

section
/-! A coprime global pair on the affine chart with a monic section at infinity. Each column has the given germs at all specified points. -/
variable {ι : Type*} [Fintype ι] (x : ι → K) (n : ι → ℕ)
    (A B : ι → K[X])

theorem split_jets [Infinite K] [Nonempty ι] (inj : Function.Injective x)
    (hn : ∀ i, 0 < n i) (unit : ∀ i, (A i).eval (x i) ≠ 0 ∨ (B i).eval (x i) ≠ 0)
    (hd : (∑ i, n i) ≤ d) :
    ∃ f g : K[X], f.Monic ∧ f.natDegree = d ∧ g.natDegree ≤ ∑ i, n i ∧ IsCoprime f g ∧
      ∀ i, (X - C (x i)) ^ n i ∣ f - A i ∧ (X - C (x i)) ^ n i ∣ g - B i := by
  obtain ⟨a,u⟩ := fit x n A inj
  obtain ⟨b,v⟩ := fit x n B inj
  have ne : modulus x n ≠ 1 := by
    intro h
    have := modulus_degree x n
    rw [h,natDegree_one] at this
    exact (Finset.sum_pos (s:=Finset.univ) (fun i _ => hn i) Finset.univ_nonempty).ne' this.symm
  have p := primitive_at_support x n A B hn unit u v
  obtain ⟨f,g,r,s,mo,k,z,c⟩ := interpolate (modulus_monic x n) ne p
    ((modulus_degree x n).le.trans hd)
  refine ⟨f,g,mo,k,z.trans (modulus_degree x n).le,c,fun i => ?_⟩
  have y : (X - C (x i)) ^ n i ∣ modulus x n :=
    Finset.dvd_prod_of_mem (fun j => (X - C (x j)) ^ n j) (Finset.mem_univ i)
  rw [← sub_add_sub_cancel f a,← sub_add_sub_cancel g b]
  exact ⟨dvd_add (y.trans r) (u i),dvd_add (y.trans s) (v i)⟩
end

section
/-! On the rational normalization degree seven suffices for arbitrary compatible nonzero values at four branches and an arbitrary primitive vector on the marked third neighbourhood. -/
theorem four_branches [Infinite K] (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (A B : Fin 4 → K) (unit : ∀ j, A j ≠ 0 ∨ B j ≠ 0)
    (h : a.eval (x none) ≠ 0 ∨ b.eval (x none) ≠ 0) (hd : 7 ≤ d) :
    ∃ f g : K[X], f.Monic ∧ f.natDegree = d ∧ g.natDegree ≤ 7 ∧ IsCoprime f g ∧
      (X - C (x none)) ^ 3 ∣ f - a ∧ (X - C (x none)) ^ 3 ∣ g - b ∧
      ∀ i, f.eval (x (some i)) = A i ∧ g.eval (x (some i)) = B i := by
  let n : Option (Fin 4) → ℕ := fun i => i.elim 3 (fun _ => 1)
  let a' : Option (Fin 4) → K[X] := fun i => i.elim a (fun j => C (A j))
  let b' : Option (Fin 4) → K[X] := fun i => i.elim b (fun j => C (B j))
  have hs : (∑ i, n i) = 7 := by simp [Fintype.sum_option,n]
  have hu : ∀ i, (a' i).eval (x i) ≠ 0 ∨ (b' i).eval (x i) ≠ 0 := by
    rintro (_|i)
    · exact h
    · simpa [a',b'] using unit i
  obtain ⟨f,g,r,s,o,c,v⟩ := split_jets x n a' b' inj (by rintro (_|i) <;> simp [n])
    hu (hs.le.trans hd)
  refine ⟨f,g,r,s,o.trans hs.le,c,(v none).1,(v none).2,fun i => ?_⟩
  simpa only [n,Option.elim_some,pow_one,dvd_iff_isRoot,IsRoot.def,a',b',eval_sub,
    eval_C,sub_eq_zero] using v (some i)
end

section
/-! Homogenize a Bézout identity to check coprimality on the other chart of the normalization, even for two unequal degrees. -/
theorem coprime_reverse (u : IsCoprime f g) (hf : f.Monic) (df : f.natDegree = d)
    (dg : g.natDegree ≤ e) : IsCoprime (reflect d f) (reflect e g) := by
  obtain ⟨p,q,r⟩ := u
  let N := max (p.natDegree + d) (q.natDegree + e)
  have a : p.natDegree + d ≤ N := le_max_left _ _
  have b : q.natDegree + e ≤ N := le_max_right _ _
  have t : (reflect d f).coeff 0 = 1 := by
    rw [← df,← reverse,coeff_zero_reverse,hf.leadingCoeff]
  have ne : reflect d f ≠ 0 := fun h => by simp [h] at t
  apply isCoprime_of_irreducible_dvd (fun h => ne h.1)
  intro z i v w
  have dv : z ∣ (X : K[X]) ^ N := by
    rw [← reflect_one,← r,reflect_add]
    apply dvd_add
    · rw [show N = (N-d)+d from (Nat.sub_add_cancel (by omega)).symm,
        reflect_mul p f (by omega) df.le]
      exact dvd_mul_of_dvd_right v _
    · rw [show N = (N-e)+e from (Nat.sub_add_cancel (by omega)).symm,
        reflect_mul q g (by omega) dg]
      exact dvd_mul_of_dvd_right w _
  have dx := (i.associated_of_dvd irreducible_X (i.prime.dvd_of_dvd_pow dv)).dvd'
  exact one_ne_zero (t.symm.trans (X_dvd_iff.mp (dx.trans v)))
end

section
/-! A prescribed third-order direction and four branch vectors are realized by a pair generating on both charts of the coarse normalization. Transition is the line bundle of each prescribed degree. -/
structure Generating (d e : ℕ) (f g : K[X]) : Prop where
  first : f.natDegree ≤ d
  second : g.natDegree ≤ e
  affine : IsCoprime f g
  infinity : IsCoprime (reflect d f) (reflect e g)

theorem Generating.transition {R : Type*} [CommRing R] (φ : K →+* R)
    (t : R) [Invertible t] (h : Generating d e f g) :
    eval₂ φ (⅟t) (reflect d f) * t ^ d = eval₂ φ t f ∧
    eval₂ φ (⅟t) (reflect e g) * t ^ e = eval₂ φ t g :=
  ⟨eval₂_reflect_mul_pow φ t d f h.first,eval₂_reflect_mul_pow φ t e g h.second⟩

theorem normalization [Infinite K] (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (A B : Fin 4 → K) (unit : ∀ j, A j ≠ 0 ∨ B j ≠ 0)
    (h : a.eval (x none) ≠ 0 ∨ b.eval (x none) ≠ 0) (hd : 7 ≤ d) (he : 7 ≤ e) :
    ∃ f g : K[X], Generating d e f g ∧
      (X - C (x none)) ^ 3 ∣ f - a ∧ (X - C (x none)) ^ 3 ∣ g - b ∧
      ∀ i, f.eval (x (some i)) = A i ∧ g.eval (x (some i)) = B i := by
  obtain ⟨f,g,u,p,q,h₁,h₂,h₃,h₄⟩ := four_branches x inj A B unit h hd
  exact ⟨f,g,⟨p.le,q.trans he,h₁,coprime_reverse h₁ u p (q.trans he)⟩,h₂,h₃,h₄⟩
end

end
end EPI.FastChain.Interpolation
