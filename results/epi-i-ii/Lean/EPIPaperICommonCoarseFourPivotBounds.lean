import EPIPaperICommonCoarseRankBoundFromFourMatrices

/-! I, §7.5. Choose the common pole and the exponents for one determinant-one matrix at all four ends. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. The least exponents of the two components of a subline are computed by Euclidean division. -/
open Finset

/-- Target row orders minus the order of the subline on one branch.
The quotient has order equal to the sum of the targets minus the subline. -/
structure RowShift where
  m : ℕ
  pos : 0 < m
  a : ℤ
  b : ℤ

namespace RowShift
variable (s : RowShift)

def low (x : ℤ) := -(x / s.m)
def u := s.low s.a
def v := s.low s.b

theorem remainder (x : ℤ) :
    x + s.m * s.low x = x % (s.m:ℤ) := by
  rw [low,mul_neg,← sub_eq_add_neg,Int.emod_def]

theorem bounds (x : ℤ) :
    0 ≤ x + s.m * s.low x ∧ x + s.m * s.low x < s.m := by
  rw [s.remainder]
  have h : (0:ℤ) < s.m := by exact_mod_cast s.pos
  exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

theorem exact_low (x : ℤ) (h : (s.m:ℤ) ∣ x) : x + s.m * s.low x = 0 :=
  (s.remainder x).trans (Int.emod_eq_zero_of_dvd h)

def shift (r : ℕ) : RowShift where
  m := s.m
  pos := s.pos
  a := s.a + s.m * (r:ℤ)
  b := s.b + s.m * (r:ℤ)
end RowShift
end

section
/-! I, §7.5. Choose a common pole and a polynomial degree for the four branches. -/
open Finset

/-- Orders for two pairs before adding the marked pole. The pivot
is the first row on the initial branch and the second on its mate. -/
structure FourShifts where
  finite : Fin 3 → RowShift
  last : RowShift
  start : ∀ i, i ≠ 1 → ((finite i).m:ℤ) ∣ (finite i).a
  paired : ((finite 1).m:ℤ) ∣ (finite 1).b
  infinity : (last.m:ℤ) ∣ last.b

namespace FourShifts
variable (f : FourShifts)

def uFin (i : Fin 3) := (f.finite i).u
def vFin (i : Fin 3) := (f.finite i).v
def uLast := -(∑ i, f.uFin i)
def vLast (N : ℕ) := -(∑ i, f.vFin i) - N

/-- The second component has a monic polynomial of degree N.
The additional pole r must give equality for that component and
an inequality for the first. -/
def Fits (r N : ℕ) :=
  4 ≤ N ∧ f.last.u ≤ f.uLast + r ∧ f.vLast N + r = f.last.v

theorem fit (R : ℕ) : ∃ r N, R ≤ r ∧ f.Fits r N := by
  let r := R + (f.last.u - f.uLast).toNat + (f.last.v + (∑ i, f.vFin i) + 4).toNat
  refine ⟨r,((r:ℤ) - (∑ i, f.vFin i) - f.last.v).toNat,?_⟩
  unfold Fits vLast
  dsimp [r]
  omega
end FourShifts
end

section
/-! I, §7.5. Four inequalities for the entries of an integral matrix of determinant one. -/
variable {s : RowShift} {f : FourShifts} {r N : ℕ}

/-- For a determinant-one matrix with columns (U,V) and
(W,(1+VW)/U), measure the orders of U, V, W and 1+VW respectively. -/
structure RowShift.Sufficient (s : RowShift) (i j k : ℤ) (l : ℕ) : Prop where
  first : 0 ≤ s.a + s.m*i
  second : 0 ≤ s.b + s.m*j
  third : 0 ≤ -s.b + s.m*k
  fourth : 0 ≤ -(s.a + s.m*i) + s.m*(l:ℤ)

def RowShift.precision (s : RowShift) (i : ℤ) := (s.a + s.m*i).toNat

theorem RowShift.precision_bound {i : ℤ} {l : ℕ} (h : s.precision i ≤ l) :
    0 ≤ -(s.a + s.m*i) + s.m*(l:ℤ) := by
  have p : (1:ℤ) ≤ s.m := by exact_mod_cast s.pos
  have t := mul_le_mul_of_nonneg_right p (Int.natCast_nonneg l)
  unfold precision at h
  omega

namespace FourShifts
def wFin (f : FourShifts) (i : Fin 3) := -f.vFin i + if i = 1 then 0 else 1
def required (l : ℕ) (i : Fin 3) := if i = 1 then l else 0
def precision (f : FourShifts) (r : ℕ) :=
  max ((f.finite 1).precision (f.uFin 1)) ((f.last.shift r).precision f.uLast)
end FourShifts
end

section
/-! I, §7.5. The pole and polynomial choice suffices on all four axes. -/
variable {s : RowShift} {f : FourShifts} {r N : ℕ}

namespace FourShifts

theorem finite_bounds (f : FourShifts) (r : ℕ) (i : Fin 3) :
    (f.finite i).Sufficient (f.uFin i) (f.vFin i) (f.wFin i) (required (f.precision r) i) := by
  have p := (f.finite i).bounds (f.finite i).b
  refine ⟨((f.finite i).bounds _).1,p.1,?_,?_⟩
  · rw [wFin,mul_add,mul_neg]
    unfold vFin RowShift.v
    by_cases h : i = 1
    · subst i
      rw [ite_eq_left rfl,mul_zero]
      have b := (f.finite 1).exact_low _ f.paired
      omega
    rw [ite_eq_right h,mul_one]
    omega
  by_cases h : i = 1
  · subst i
    exact RowShift.precision_bound (le_max_left _ _)
  rw [required,ite_eq_right h,Nat.cast_zero,mul_zero,add_zero,uFin,RowShift.u,
    (f.finite i).exact_low _ (f.start i h),neg_zero]

theorem Fits.last_bounds (h : f.Fits r N) :
    (f.last.shift r).Sufficient f.uLast (f.vLast N) (-f.vLast N) (f.precision r) := by
  have e : (f.last.shift r).b + (f.last.shift r).m * f.vLast N = 0 := by
    dsimp [RowShift.shift]
    rw [add_assoc,← mul_add,add_comm _ (f.vLast N),h.2.2]
    exact f.last.exact_low _ f.infinity
  refine ⟨?_,e.ge,?_,RowShift.precision_bound (le_max_right _ _)⟩
  · dsimp [RowShift.shift]
    rw [add_assoc,← mul_add,add_comm _ f.uLast]
    exact ((f.last.bounds _).1).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left h.2.1 (Int.natCast_nonneg _)) _)
  rw [mul_neg,← neg_add,e,neg_zero]
end FourShifts
end

end
end EPI.FastChain.Coarse
