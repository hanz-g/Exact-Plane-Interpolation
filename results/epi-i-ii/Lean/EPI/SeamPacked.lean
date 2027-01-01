import EPI.SeamFreeKernel

/-! Finite triangle coordinates over a commutative ring. They use the same monomial order as the Hasse jet matrix and work before or after any specialization. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

open EPIShared.ActualAtSitesMatrix
variable {ι : Type*} {l : ι → ℕ}

def slot (i : Column n) : Fin 2 →₀ ℕ := EPI.PolynomialJet.index i.2.val i.2.rev.val

theorem slot_degree (i : Column n) : (slot i).degree = i.1.val := by
  rw [slot,index_degree,rev_total]

theorem slot_inj (n : ℕ) : Function.Injective (slot (n:=n)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ t
  have p := congrArg Finsupp.degree t
  rw [slot_degree,slot_degree] at p
  have h : a = b := Fin.ext p
  subst b
  have u : i = j := Fin.ext (index_eq.mp t).1
  rw [u]

theorem slot_exists {d : Fin 2 →₀ ℕ} (b : d.degree < n) : ∃ i : Column n, slot i = d := by
  obtain ⟨j,k⟩ := every_index d
  exact ⟨⟨⟨_,b⟩,j⟩,k⟩

def unpack (c : Column n → A) : Bin A := ∑ i, monomial (slot i) (c i)
def pack (n : ℕ) (f : Bin A) (i : Column n) := f.coeff (slot i)

theorem pack_unpack (c : Column n → A) : pack n (unpack c) = c := by
  funext j
  simp [pack,unpack,coeff_monomial,(slot_inj n).eq_iff]

theorem outside (c : Column n → A) {d : Fin 2 →₀ ℕ} (b : n ≤ d.degree) :
    (unpack c).coeff d = 0 := by
  rw [unpack,coeff_sum]
  apply sum_eq_zero
  intro i _
  rw [coeff_monomial]
  have l : slot i ≠ d := fun t => not_lt_of_ge b (by rw [← t,slot_degree];exact i.1.isLt)
  simp [l]

theorem unpack_pack (b : P = 0 ∨ P.totalDegree < n) : unpack (pack n P) = P := by
  ext d
  rcases lt_or_ge d.degree n with t|t
  · obtain ⟨i,rfl⟩ := slot_exists t
    exact congrFun (pack_unpack (pack n P)) i
  rw [outside _ t]
  rcases b with rfl|b
  · rfl
  exact (notMem_support_iff.mp (fun h => not_lt_of_ge
    (t.trans (show d.degree ≤ P.totalDegree from le_totalDegree h)) b)).symm

theorem unpack_bound (c : Column n → A) :
    unpack c = 0 ∨ (unpack c).totalDegree < n := by
  by_cases t : n = 0
  · left
    subst n
    ext d
    exact outside c (Nat.zero_le _)
  right
  apply lt_of_le_of_lt _ (show n-1<n by omega)
  apply Finset.sup_le
  intro d h
  have b : d.degree < n := lt_of_not_ge (fun l => mem_support_iff.mp h (outside c l))
  change d.degree ≤ n-1
  omega

theorem unpack_map (φ : A →+* T) (c : Column n → A) :
    MvPolynomial.map φ (unpack c) = unpack (φ ∘ c) := by simp [unpack]

end
end EPI.Incidence.Coble.Seam
