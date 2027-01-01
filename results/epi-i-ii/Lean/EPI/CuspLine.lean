import EPI.CuspTip
import EPI.TorsionNormalizeColumn

/-! Coordinates on the first homogeneous layer and the two normal columns for the decic test. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

def coord (K : Type*) [Field K] (i : Fin 2) : R K := MvPolynomial.X i

theorem linear_split (h : ℓ.IsHomogeneous 1) :
    ∃ a b : K, ℓ = a • coord K 0 + b • coord K 1 := by
  let m := fun i : Fin 2 => Finsupp.single i (1:ℕ)
  have u : ℓ.support ⊆ {m 0,m 1} := by
    intro i t
    have j : i.degree = 1 := by
      by_contra w
      have y := mem_support_iff.mp t
      rw [← homogeneousComponent_eq_self h,coeff_homogeneousComponent,ite_eq_right w] at y
      exact y rfl
    rw [degree_eq] at j
    have y : i = EPI.PolynomialJet.index (i 0) (i 1) := (index_eta i).symm
    rcases show (i 0 = 1 ∧ i 1 = 0) ∨ (i 0 = 0 ∧ i 1 = 1) by omega with c|c
    · rw [y,c.1,c.2]
      simp [EPI.PolynomialJet.index,m]
    rw [y,c.1,c.2]
    simp [EPI.PolynomialJet.index,m]
  have t : ℓ = ∑ i ∈ ({m 0,m 1} : Finset _), monomial i (ℓ.coeff i) := by
    refine ℓ.as_sum.trans (sum_subset u ?_)
    intro i _ k
    rw [notMem_support_iff.mp k,map_zero]
  have d : m 0 ≠ m 1 := by
    intro e
    have p := DFunLike.congr_fun e 0
    simp [m] at p
  refine ⟨ℓ.coeff (m 0),ℓ.coeff (m 1),?_⟩
  rw [sum_pair d] at t
  simpa only [coord,MvPolynomial.X,smul_monomial,smul_eq_mul,mul_one] using t

def lineColumn (v : Ten → K × K) (f : R K) :
    R K →ₗ[K] (Row (ordersOf decic) → K) :=
  (tip decic).comp (LinearMap.mulRight K (top 2 (shift (v 0) f)))

theorem line_compatible (t : MarkedPair p v w) (h : Coeff p f g)
    (i : Fin 2) (b : Row (ordersOf decic)) :
    Related p (lineColumn v f (coord K i) b) (lineColumn w g (coord L i) b) :=
  tip_compatible (show Coeff p (coord K i * top 2 (shift (v 0) f))
    (coord L i * top 2 (shift (w 0) g)) from (polynomialLink p).mul
      (show Coeff p (coord K i) (coord L i) from Coeff.monomial' p _ (.one p))
      ((h.translated t 0).top_pair 2)) decic b

theorem normal_line
    {a : K} {b : L} (z : Related p a b) :
    Coeff p (coord K 0 + a • coord K 1) (coord L 0 + b • coord L 1) := by
  have l (i) : Coeff p (coord K i) (coord L i) := Coeff.monomial' p _ (.one p)
  exact (polynomialLink p).add (l 0) ((polynomialLink p).smul z (l 1))

end
end EPI.Incidence.Coble.Cusp
