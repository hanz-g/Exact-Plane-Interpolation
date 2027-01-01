import EPI.SeamFixedRank

/-! The eleven-row response factors through the actual cokernel of the fixed map. No choices of lifts of the higher plane polynomials enter the resulting value. -/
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

variable {ξ η : Aux K}

variable {y : Fixed v}


abbrev space (x : Point K) (j f : R K) := LinearMap.range (fixedMap (site x) j f)
abbrev Obstructions (x : Point K) (j f : R K) := Outputs K ⧸ space x j f

def residue (x : Point K) (j f : R K) :=
  (space x j f).mkQ.comp (readRows sizes)

theorem small_iff : Small w ↔ readRows sizes w = 0 := extract_zero.symm

theorem in_space (x : Point K) (j f : R K) (w : Levels → R K) :
    residue x j f w = 0 ↔ ∃ y : Fixed (site x), Small (planes (site x) j f y - w) := by
  rw [residue,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  simp_rw [small_iff,map_sub,sub_eq_zero]
  rfl

theorem Response.kernel [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Nodal (point e) j) (u : Aligned (point e) f)
    (t : Response (point e) f w z) (l : residue (point e) j f w = 0) : z = 0 := by
  obtain ⟨y,k⟩ := (in_space _ _ _ _).mp l
  have m : Small (w - planes (site (point e)) j f y) := by
    rw [small_iff,map_sub,sub_eq_zero]
    rw [small_iff,map_sub,sub_eq_zero] at k
    exact k.symm
  have b := t.replace a.chart m
  have d := (entries_free _ y).trivial (g₀:=inflate trims y.2.2) a u b.constant
  change Response (point e) f (planes (site (point e)) j f y) 0 at d
  exact b.unique e u d (by rw [sub_self,small_iff,map_zero])

theorem Response.same [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Nodal (point e) j) (u : Aligned (point e) f)
    (l : Response (point e) f w z) (t : Response (point e) f w' z')
    (h : residue (point e) j f w = residue (point e) j f w') : z = z' :=
  sub_eq_zero.mp ((l.sub t).kernel e a u (by rw [map_sub,h,sub_self]))

end
end EPI.Incidence.Coble.Seam
