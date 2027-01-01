import EPI.SeamPacked

/-! Blockwise coordinates. The twelve equations have 276 more entries than the auxiliary polynomials. The triangular numbers telescope. -/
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

def extract (l : ι → ℕ) (w : ι → Bin A) (i : Row l) := pack (l i.1) (w i.1) i.2
def inflate (l : ι → ℕ) (a : Row l → A) (i : ι) := unpack (fun j => a ⟨i,j⟩)

theorem extract_inflate (l : ι → ℕ) (a : Row l → A) :
    extract l (inflate l a) = a := by
  funext i
  rw [extract,inflate,pack_unpack]

theorem extract_zero {u : ι → R K} :
    extract l u = 0 ↔ ∀ i, u i ∈ markedIdeal (0,0) ^ l i := by
  constructor
  · intro b i
    rw [marked_iff,unshift]
    intro x y h
    obtain ⟨j,r⟩ := slot_exists (d:=EPI.PolynomialJet.index x y) (by rwa [index_degree])
    rw [← r]
    exact congrFun b ⟨i,j⟩
  intro b
  funext i
  have t := low (b i.1) (slot i.2) (by rw [slot_degree];exact i.2.1.isLt)
  rw [unshift] at t
  exact t

theorem inflate_add (l : ι → ℕ) (a b : Row l → A) :
    inflate l (a+b) = inflate l a + inflate l b := by
  funext i
  simp [inflate,unpack,Finset.sum_add_distrib]

theorem inflate_smul (l : ι → ℕ) (c : K) (a : Row l → K) :
    inflate l (c • a) = c • inflate l a := by
  funext i
  simp only [inflate,unpack,Pi.smul_apply,Finset.smul_sum,smul_monomial]

def readRows (l : ι → ℕ) : (ι → R K) →ₗ[K] (Row l → K) where
  toFun := extract l
  map_add' a b := by funext i;rfl
  map_smul' a b := by funext i;rfl

def sizes (i : Levels) := 1+2*i.val
def trims (i : Levels) := sizes i-2

abbrev Outputs (A : Type*) := Row sizes → A
abbrev Aux (A : Type*) := Row trims → A

theorem short_inflate (a : Aux K) (i : Levels) :
    Short (sizes i) (inflate trims a i) := by
  rcases unpack_bound (n:=trims i) (fun j => a ⟨i,j⟩) with k|k
  · exact .inl k
  right
  change (inflate trims a i).totalDegree < sizes i - 2 at k
  omega

theorem block_gap (K : Type*) [Field K] :
    finrank K (Outputs K) = finrank K (Aux K) + 276 := by
  rw [finrank_pi,finrank_pi,card_row,card_row]
  decide +kernel

end
end EPI.Incidence.Coble.Seam
