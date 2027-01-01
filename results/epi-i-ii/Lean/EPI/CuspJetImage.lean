import EPI.CuspClass
import EPI.TorsionStrictRank

/-! The image of the packed Hasse matrix is identified with the Taylor data of actual polynomials. At each point it contains exactly the indicated coefficients below the cutoff. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

open EPIShared.ActualAtSitesMatrix BiranII

variable {a : Div} {y : Row (ordersOf a) → K}

def jetData (v : Ten → K × K) (P : R K) (a : Div) (i : Row (ordersOf a)) : K :=
  (shift (v i.1) P).coeff (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val)

theorem jet_matrix_data (a : Div) (d : ℕ) (v : Ten → K × K) (c : Lower K d) :
    (jetMatrix v (ordersOf a) d).mulVec (packSource K d c) =
    jetData v (polynomial K d c) a := by
  rw [jet_apply]
  funext i
  exact (coefficient_jet (v i.1) c i.2.1 i.2.2).symm

theorem in_image_iff :
    y ∈ LinearMap.range (jetMatrix v (ordersOf a) (a.1.toNat+1)).mulVecLin ↔
      ∃ P : R K, P.totalDegree ≤ a.1.toNat ∧ jetData v P a = y := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨c,rfl⟩ := (packSource K _).surjective u
    exact ⟨_,polynomial_degree c,(jet_matrix_data a _ v c).symm⟩
  · rintro ⟨P,l,rfl⟩
    have h : P ∈ LinearMap.range (polynomial K (a.1.toNat+1)) := by
      rwa [polynomial_range,mem_restrictTotalDegree]
    obtain ⟨c,rfl⟩ := h
    exact ⟨_,jet_matrix_data a _ v c⟩

def edge (q : R K) (i : Row (ordersOf partner)) : K :=
  if i.1 = 0 then q.coeff (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val) else 0

variable {q : R K}

theorem edge_iff : jetData v f partner = edge q ↔
    ∀ i : Ten, ∀ u : Fin 2 →₀ ℕ, u.degree < ordersOf partner i →
    (shift (v i) f).coeff u = if i = 0 then q.coeff u else 0 := by
  constructor
  · intro r i u h
    obtain ⟨j,e⟩ := every_index u
    have b := congrFun r ⟨i,⟨u.degree,h⟩,j⟩
    change (shift (v i) f).coeff (EPI.PolynomialJet.index j.val j.rev.val) =
      if i = 0 then q.coeff (EPI.PolynomialJet.index j.val j.rev.val) else 0 at b
    rwa [e] at b
  · intro h
    funext i
    exact h i.1 _ (by rw [index_degree,rev_total];exact i.2.1.isLt)

end
end EPI.Incidence.Coble.Cusp
