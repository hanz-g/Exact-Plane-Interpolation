import BiranIIRegular
import BiranIISites

/-! Nonempty open loci from a single configuration witness. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {ι : Type*}

theorem regular_layer (i : ι) {k : ℕ} (c : Layer K k) (j : ℕ) (r : Fin (j+1)) :
    scalarRegular (fun p : ι → K × K => hasseLayer (p i) k j c r) := by
  change scalarRegular (fun p : ι → K × K =>
    (∑ l, c l • deltaJet (p i) l.val l.rev.val j) r)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,deltaJet,digit]
  apply reg_sum
  intro l
  exact reg_mul (reg_const _) (reg_mul
    (reg_mul (reg_pow (reg_fst i) _) (reg_const _))
    (reg_mul (reg_pow (reg_snd i) _) (reg_const _)))

theorem regular_site [Fintype ι] {d : ℕ} (n : ι → ℕ) (c : Lower K d) :
    vectorRegular (fun p : ι → K × K => atSites n p d c) := by
  apply reg_pi
  intro i
  apply reg_pi
  intro j
  apply reg_pi
  intro r
  apply reg_vector
  simp only [site_sum,Finset.sum_apply]
  exact reg_sum (f := fun l p => hasseLayer (p i) l.val j.val (c l) r)
    (fun l => regular_layer i (c l) j.val r)

variable {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V]

theorem rank_certificate (F : (ι → K × K) → V →ₗ[K] W)
    (h : ∀ x, vectorRegular (fun p => F p x)) (q : ι → K × K)
    {m : ℕ} (x : Fin m → V) (c : Fin m → W →ₗ[K] K)
    (h0 : ∀ i j, c i (F q (x j)) = if i = j then 1 else 0) :
    ∃ P : MvPolynomial (ι × Bool) K, MvPolynomial.eval (components q) P = 1 ∧
      ∀ p, MvPolynomial.eval (components p) P ≠ 0 → m ≤ finrank K (range (F p)) := by
  choose R hR using fun i j => h (x j) (c i)
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (ι × Bool) K) := Matrix.of R
  have hu : (MvPolynomial.eval (components q)).mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact (hR i j q).trans (h0 i j)
  refine ⟨M.det, by rw [RingHom.map_det,hu,Matrix.det_one],?_⟩
  intro p hp
  rw [RingHom.map_det] at hp
  let w : Fin m → range (F p) := fun j => ⟨F p (x j),mem_range_self _ _⟩
  let e := (LinearMap.pi c).comp (range (F p)).subtype
  have eq : e ∘ w = ((MvPolynomial.eval (components p)).mapMatrix M).col := by
    funext j i
    exact (hR i j p).symm
  have hw : LinearIndependent K w := by
    apply LinearIndependent.of_comp e
    rw [eq]
    exact Matrix.linearIndependent_cols_of_det_ne_zero hp
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

theorem principal_kernel (F : (ι → K × K) → V →ₗ[K] W)
    (h : ∀ x, vectorRegular (fun p => F p x)) (q : ι → K × K) :
    ∃ P : MvPolynomial (ι × Bool) K, MvPolynomial.eval (components q) P = 1 ∧
      ∀ p, MvPolynomial.eval (components p) P ≠ 0 →
        finrank K (ker (F p)) ≤ finrank K (ker (F q)) := by
  let R := range (F q)
  let b := Module.finBasis K R
  obtain ⟨l,hl⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  choose x hx using (fun j => (b j).property : ∀ j, ∃ v, F q v = (b j).val)
  have h0 : ∀ i j, ((b.coord i).comp l) (F q (x j)) = if i = j then 1 else 0 := by
    intro i j
    have e : l (b j).val = b j := LinearMap.congr_fun hl (b j)
    rw [hx, LinearMap.comp_apply, e, b.coord_apply, b.repr_self_apply]
    simp [eq_comm]
  obtain ⟨P,hP,he⟩ := rank_certificate F h q x _ h0
  refine ⟨P,hP,?_⟩
  intro p hp
  have ht := he p hp
  have a := (F p).finrank_range_add_finrank_ker
  have b0 := (F q).finrank_range_add_finrank_ker
  change finrank K (range (F q)) ≤ _ at ht
  omega

end
end BiranII
