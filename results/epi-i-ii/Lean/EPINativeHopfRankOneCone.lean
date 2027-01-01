import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.MvPolynomial.Eval

/-! The actual affine rank-one coordinate algebra. Its origin has height
at least a+b+1 for matrices with a+1 rows and b+1 columns: a strict chain
of prime ideals is obtained by deleting the first a rows, then all b+1
columns. No dimension or irreducibility of the Segre cone is assumed. -/
namespace EPI.NativeHopf
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev RankOnePoly (a b : ℕ) := MvPolynomial (Fin (a+1) ⊕ Fin (b+1)) k

def coordinate (a b : ℕ) (i : Fin (a+1)) (j : Fin (b+1)) : RankOnePoly k a b :=
  X (Sum.inl i) * X (Sum.inr j)

def parameterMap (a b : ℕ) :
    MvPolynomial (Fin (a+1) × Fin (b+1)) k →ₐ[k] RankOnePoly k a b :=
  aeval fun ij => coordinate k a b ij.1 ij.2

def cone (a b : ℕ) : Subalgebra k (RankOnePoly k a b) := (parameterMap k a b).range

def conePresentation (a b : ℕ) :
    MvPolynomial (Fin (a+1) × Fin (b+1)) k →ₐ[k] cone k a b :=
  (parameterMap k a b).rangeRestrict

theorem conePresentation_surjective (a b : ℕ) :
    Function.Surjective (conePresentation k a b) :=
  AlgHom.rangeRestrict_surjective _

instance coneFiniteType (a b : ℕ) : Algebra.FiniteType k (cone k a b) :=
  Algebra.FiniteType.of_surjective (conePresentation k a b) (conePresentation_surjective k a b)

def z (a b : ℕ) (i : Fin (a+1)) (j : Fin (b+1)) : cone k a b :=
  conePresentation k a b (X (i,j))

theorem z_val (a b : ℕ) (i : Fin (a+1)) (j : Fin (b+1)) :
    ((z k a b i j : cone k a b) : RankOnePoly k a b) = coordinate k a b i j := by
  change parameterMap k a b (X (i,j)) = coordinate k a b i j
  exact aeval_X _ _

theorem rank_one_relation (a b : ℕ) (i i' : Fin (a+1)) (j j' : Fin (b+1)) :
    z k a b i j * z k a b i' j' = z k a b i j' * z k a b i' j := by
  apply Subtype.ext
  change ((z k a b i j : cone k a b) : RankOnePoly k a b) *
      ((z k a b i' j' : cone k a b) : RankOnePoly k a b) =
    ((z k a b i j' : cone k a b) : RankOnePoly k a b) *
      ((z k a b i' j : cone k a b) : RankOnePoly k a b)
  rw [z_val, z_val, z_val, z_val]
  unfold coordinate
  ring

def origin (a b : ℕ) : Ideal (cone k a b) :=
  Ideal.span (Set.range fun ij : Fin (a+1) × Fin (b+1) => z k a b ij.1 ij.2)

def originEval (a b : ℕ) : cone k a b →ₐ[k] k :=
  (aeval fun _ : Fin (a+1) ⊕ Fin (b+1) => (0 : k)).comp (cone k a b).val

@[simp] theorem originEval_z (a b : ℕ) (i : Fin (a+1)) (j : Fin (b+1)) :
    originEval k a b (z k a b i j) = 0 := by
  change (aeval fun _ : Fin (a+1) ⊕ Fin (b+1) => (0 : k))
    ((z k a b i j : cone k a b) : RankOnePoly k a b) = 0
  rw [z_val, coordinate, map_mul, aeval_X, aeval_X, mul_zero]

theorem origin_eq_ker (a b : ℕ) :
    origin k a b = RingHom.ker (originEval k a b).toRingHom := by
  let R := cone k a b
  let O := origin k a b
  let π := Ideal.Quotient.mkₐ k O
  let f₀ : MvPolynomial (Fin (a+1) × Fin (b+1)) k →ₐ[k] k := aeval fun _ => 0
  let q := conePresentation k a b
  have h₀ : (originEval k a b).comp q = f₀ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    change originEval k a b (z k a b i j) = f₀ (X (i,j))
    rw [originEval_z]
    exact (aeval_X (R := k) (fun _ : Fin (a+1) × Fin (b+1) => (0 : k)) (i,j)).symm
  have hπ : π.comp q = (Algebra.ofId k (R ⧸ O)).comp f₀ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    change π (z k a b i j) = algebraMap k (R ⧸ O) (f₀ (X (i,j)))
    have hz : z k a b i j ∈ O := Ideal.subset_span ⟨(i,j),rfl⟩
    rw [show f₀ (X (i,j)) = 0 from aeval_X (R := k)
        (fun _ : Fin (a+1) × Fin (b+1) => (0 : k)) (i,j), map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact RingHom.mem_ker.mpr (originEval_z k a b i j)
  · intro r hr
    obtain ⟨p,rfl⟩ := conePresentation_surjective k a b r
    have he : originEval k a b (q p) = 0 := RingHom.mem_ker.mp hr
    have hf : f₀ p = 0 := (AlgHom.congr_fun h₀ p).symm.trans he
    change q p ∈ O
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (q p) = 0
    have hq := AlgHom.congr_fun hπ p
    change π (q p) = algebraMap k (R ⧸ O) (f₀ p) at hq
    rw [hf,map_zero] at hq
    exact hq

theorem origin_isMaximal (a b : ℕ) : (origin k a b).IsMaximal := by
  rw [origin_eq_ker]
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨algebraMap k (cone k a b) r, (originEval k a b).commutes r⟩

/-- Delete initial rows, leaving one row, and then delete columns. -/
def deleteValue (a b n : ℕ) :
    Fin (a+1) ⊕ Fin (b+1) → RankOnePoly k a b
  | Sum.inl i => if i.val < min n a then 0 else X (Sum.inl i)
  | Sum.inr j => if j.val < n-a then 0 else X (Sum.inr j)

def deleteMap (a b n : ℕ) : RankOnePoly k a b →ₐ[k] RankOnePoly k a b :=
  aeval (deleteValue k a b n)

def deleteOnCone (a b n : ℕ) : cone k a b →ₐ[k] RankOnePoly k a b :=
  (deleteMap k a b n).comp (cone k a b).val

theorem deleteOnCone_z (a b n : ℕ) (i : Fin (a+1)) (j : Fin (b+1)) :
    deleteOnCone k a b n (z k a b i j) =
      deleteValue k a b n (Sum.inl i) * deleteValue k a b n (Sum.inr j) := by
  change deleteMap k a b n ((z k a b i j : cone k a b) : RankOnePoly k a b) = _
  rw [z_val, coordinate, deleteMap, map_mul, aeval_X, aeval_X]

private theorem deleteMap_comp (a b m n : ℕ) (h : m ≤ n) :
    (deleteMap k a b n).comp (deleteMap k a b m) = deleteMap k a b n := by
  apply MvPolynomial.algHom_ext
  intro ij
  cases ij with
  | inl i =>
    have hm : min m a ≤ min n a := min_le_min_right a h
    by_cases hi : i.val < min m a
    · have hn : i.val < min n a := hi.trans_le hm
      simp [deleteMap,deleteValue,hi,hn]
    · simp [deleteMap,deleteValue,hi]
  | inr j =>
    have hm : m-a ≤ n-a := Nat.sub_le_sub_right h a
    by_cases hj : j.val < m-a
    · have hn : j.val < n-a := hj.trans_le hm
      simp [deleteMap,deleteValue,hj,hn]
    · simp [deleteMap,deleteValue,hj]

def deletionPrime (a b n : ℕ) : PrimeSpectrum (cone k a b) :=
  ⟨RingHom.ker (deleteOnCone k a b n).toRingHom, RingHom.ker_isPrime _⟩

private theorem deletionPrime_mono (a b m n : ℕ) (h : m ≤ n) :
    deletionPrime k a b m ≤ deletionPrime k a b n := by
  change RingHom.ker (deleteOnCone k a b m).toRingHom ≤
    RingHom.ker (deleteOnCone k a b n).toRingHom
  intro x hx
  have hx₀ : deleteOnCone k a b m x = 0 := RingHom.mem_ker.mp hx
  apply RingHom.mem_ker.mpr
  have hcomp := AlgHom.congr_fun (deleteMap_comp k a b m n h)
    ((x : cone k a b) : RankOnePoly k a b)
  change deleteMap k a b n (deleteOnCone k a b m x) = deleteOnCone k a b n x at hcomp
  rw [hx₀,map_zero] at hcomp
  exact hcomp.symm

private theorem deletionPrime_lt_succ (a b n : ℕ) (hn : n < a+b+1) :
    deletionPrime k a b n < deletionPrime k a b (n+1) := by
  refine lt_of_le_not_ge (deletionPrime_mono k a b n (n+1) (Nat.le_succ _)) ?_
  intro h
  change RingHom.ker (deleteOnCone k a b (n+1)).toRingHom ≤
    RingHom.ker (deleteOnCone k a b n).toRingHom at h
  by_cases hna : n < a
  · let i : Fin (a+1) := ⟨n,by omega⟩
    let j : Fin (b+1) := ⟨0, Nat.succ_pos _⟩
    have hrow : ¬ i.val < min n a := by dsimp [i]; omega
    have hrow' : i.val < min (n+1) a := by dsimp [i]; omega
    have hcol : ¬ j.val < n-a := by dsimp [j]; omega
    have hz : deleteOnCone k a b (n+1) (z k a b i j) = 0 := by
      rw [deleteOnCone_z]
      simp [deleteValue,hrow']
    have hnz : deleteOnCone k a b n (z k a b i j) ≠ 0 := by
      rw [deleteOnCone_z]
      simpa only [deleteValue,ite_eq_right hrow,ite_eq_right hcol] using
        (mul_ne_zero (X_ne_zero (R := k) (Sum.inl i : Fin (a+1) ⊕ Fin (b+1)))
          (X_ne_zero (R := k) (Sum.inr j : Fin (a+1) ⊕ Fin (b+1))))
    exact hnz (RingHom.mem_ker.mp (h (RingHom.mem_ker.mpr hz)))
  · let i : Fin (a+1) := ⟨a,Nat.lt_succ_self _⟩
    let j : Fin (b+1) := ⟨n-a,by omega⟩
    have hrow : ¬ i.val < min n a := by dsimp [i]; omega
    have hcol : ¬ j.val < n-a := by dsimp [j]; omega
    have hcol' : j.val < n+1-a := by dsimp [j]; omega
    have hz : deleteOnCone k a b (n+1) (z k a b i j) = 0 := by
      rw [deleteOnCone_z]
      simp [deleteValue,hcol']
    have hnz : deleteOnCone k a b n (z k a b i j) ≠ 0 := by
      rw [deleteOnCone_z]
      simpa only [deleteValue,ite_eq_right hrow,ite_eq_right hcol] using
        (mul_ne_zero (X_ne_zero (R := k) (Sum.inl i : Fin (a+1) ⊕ Fin (b+1)))
          (X_ne_zero (R := k) (Sum.inr j : Fin (a+1) ⊕ Fin (b+1))))
    exact hnz (RingHom.mem_ker.mp (h (RingHom.mem_ker.mpr hz)))

theorem deletionPrime_last (a b : ℕ) :
    (deletionPrime k a b (a+b+1)).asIdeal = origin k a b := by
  have hLe : origin k a b ≤ (deletionPrime k a b (a+b+1)).asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change z k a b i j ∈ RingHom.ker (deleteOnCone k a b (a+b+1)).toRingHom
    apply RingHom.mem_ker.mpr
    change deleteOnCone k a b (a+b+1) (z k a b i j) = 0
    rw [deleteOnCone_z]
    have hj : j.val < a+b+1-a := by have h := j.isLt; omega
    simp [deleteValue,hj]
  exact ((origin_isMaximal k a b).eq_of_le (deletionPrime k a b (a+b+1)).isPrime.ne_top hLe).symm

/-- Height of the literal origin of the actual parameterized rank-one cone. -/
theorem origin_height_lower (a b : ℕ) : (a+b+1 : ℕ) ≤ (origin k a b).height := by
  let P : LTSeries (PrimeSpectrum (cone k a b)) :=
    { length := a+b+1
      toFun := fun i => deletionPrime k a b i.val
      step := fun i => deletionPrime_lt_succ k a b i.val i.isLt }
  have h := Order.length_le_height_last (p := P)
  rw [← PrimeSpectrum.height_eq_orderHeight] at h
  change (a+b+1 : ℕ) ≤ (deletionPrime k a b (a+b+1)).asIdeal.height at h
  rwa [deletionPrime_last] at h

end
end EPI.NativeHopf
