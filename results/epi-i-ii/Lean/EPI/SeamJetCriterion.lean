import EPI.SeamRecover

/-! Equivalence of the binary criterion with a finite system of plane jet equations. The auxiliary variables are unique after truncation. -/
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

theorem polynomial_bidegree (l : ∀ i, (R' i).IsHomogeneous (2*m)) :
    bidegree m (polynomial R') := by
  refine ⟨poly_hom _,fun a b y z => ?_⟩
  rw [eval_poly]
  apply IsHomogeneous.sum
  intro i _
  have h := ((l i).mul (y.pow i.rev.val)).mul (z.pow i.val)
  rwa [show 2*m+2*i.rev.val+2*i.val=4*m by have := rev_total i;omega] at h

def Jets (j f : R K) (W G : Fin (m+1) → R K) : Prop :=
  ∀ i, Division j (1+2*i.val) (translated f W i) (G i)

theorem Nodal.orders (h : Nodal x j) {G : Fin (m+1) → R K} (z : Jets j f W G) :
    Orders x f W := fun i => h.restrict (z i).remainder

theorem jet_auxiliary (h : Nodal x j) :
    Orders x f W ↔ ∃! G, Jets j f W G := by
  constructor
  · intro l
    choose G t using fun i => h.divide_jet (l i)
    exact ⟨G,t,fun g y => funext fun i => h.unique (y i) (t i)⟩
  rintro ⟨G,z,_⟩
  exact h.orders z

theorem jet_criterion [CharZero K] (e : FieldOfDefinition →+* K)
    (h : Nodal (point e) j) (t : ∀ i, Planar (point e) i.val (W i) (R' i))
    (l : ∀ i, (R' i).IsHomogeneous (2*m)) (u : Aligned (point e) f) :
    Bridge.matched (R' 0) m (polynomial R') ↔ ∃! G, Jets j f W G := by
  rw [← jet_auxiliary h]
  exact ⟨fun z => orders_of_frame e t z.generated u,fun z =>
    ⟨polynomial_bidegree l,z.recover e t u,leading R'⟩⟩

end
end EPI.Incidence.Coble.Seam
