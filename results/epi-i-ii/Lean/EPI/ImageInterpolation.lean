import EPI.ImageRestriction

/-! Homogeneous interpolation on a finite set of distinct projective parameters, including infinity. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {ι K : Type*} [Fintype ι] [Field K] {d : ℕ}

def wedge (s t : Fin 2 → K) := s 0*t 1-s 1*t 0

def vanishAt (s : Fin 2 → K) : H 2 K := C (s 1)*X 0-C (s 0)*X 1

theorem vanishing (s t : Fin 2 → K) : eval t (vanishAt s) = wedge t s := by
  simp [vanishAt,wedge,mul_comm]

theorem linear_vanish (s : Fin 2 → K) : (vanishAt s).IsHomogeneous 1 :=
  ((isHomogeneous_X K (0:Fin 2)).C_mul _).sub ((isHomogeneous_X K (1:Fin 2)).C_mul _)

def samples (f : ι → Fin 2 → K) (d : ℕ) : forms K 2 d →ₗ[K] (ι → K) where
  toFun v i := eval (f i) v.val
  map_add' a b := funext fun _ => map_add _ a.val b.val
  map_smul' c v := funext fun i => map_smul (aeval (R:=K) (f i)) c v.val

variable {f : ι → Fin 2 → K}

structure Separate (f : ι → Fin 2 → K) : Prop where
  ne : ∀ i, ∃ j, f i j ≠ 0
  distinct : ∀ i j, i ≠ j → wedge (f i) (f j) ≠ 0

theorem Separate.single (a : Separate f) (l : Fintype.card ι ≤ d+1)
    (i : ι) (u : K) :
    ∃ p : forms K 2 d, samples f d p i = u ∧ ∀ j, j ≠ i → samples f d p j = 0 := by
  classical
  let s := univ.erase i
  obtain ⟨j,h⟩ := a.ne i
  let g := ∏ b ∈ s, vanishAt (f b)
  let q := g * X j^(d-s.card)
  have z : g.IsHomogeneous s.card := by
    simpa [g] using IsHomogeneous.prod s (fun b => vanishAt (f b)) (fun _ => 1)
      (fun _ _ => linear_vanish _)
  have c : s.card ≤ d := by
    rw [show s = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ]
    omega
  have t : q.IsHomogeneous d := by
    have b := z.mul (isHomogeneous_X_pow j (d-s.card))
    rwa [Nat.add_sub_of_le c] at b
  have e : eval (f i) q ≠ 0 := by
    simp only [q,g,map_mul,map_prod,map_pow,eval_X,vanishing]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun b m =>
      a.distinct i b (mem_erase.mp m).1.symm) (pow_ne_zero _ h)
  refine ⟨⟨C (u / eval (f i) q)*q,t.C_mul _⟩,?_,?_⟩
  · change eval _ (C _ * q) = _
    rw [map_mul,eval_C,div_mul_cancel₀ _ e]
  intro b hb
  have m : b ∈ s := mem_erase.mpr ⟨hb,mem_univ _⟩
  change eval _ (C _ * q) = _
  rw [map_mul,show q = g * _ from rfl,map_mul (eval (f b)) g]
  have k : eval (f b) g = 0 := by
    rw [show g = ∏ v ∈ s, vanishAt (f v) from rfl,map_prod]
    exact prod_eq_zero m (by rw [vanishing,wedge,mul_comm,sub_self])
  rw [k,zero_mul,mul_zero]

theorem Separate.onto (a : Separate f) (l : Fintype.card ι ≤ d+1) :
    Function.Surjective (samples f d) := by
  classical
  intro y
  choose p e t using fun i => a.single l i (y i)
  refine ⟨∑ i, p i,?_⟩
  rw [map_sum]
  funext i
  rw [Finset.sum_apply,sum_eq_single i]
  · exact e i
  · exact fun j _ v => t j i v.symm
  exact fun h => (h (mem_univ i)).elim

theorem Separate.determine (a : Separate f) (l : d+1 = Fintype.card ι)
    {p : H 2 K} (h : p.IsHomogeneous d) (v : ∀ i, eval (f i) p = 0) : p = 0 := by
  let := EPI.Leading.forms_finite K d
  have dim : finrank K (forms K 2 d) = finrank K (ι → K) := by
    rw [finrank_pi,EPI.Leading.forms_rank,l]
  have e := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr (a.onto l.ge)
  exact congrArg Subtype.val (e (show samples f d ⟨p,h⟩ = samples f d 0 by
    rw [map_zero];exact funext v))

end
end EPI.Incidence.Image
