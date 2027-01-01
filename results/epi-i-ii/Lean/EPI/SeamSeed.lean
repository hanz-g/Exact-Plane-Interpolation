import EPI.SeamPlane

/-! A simultaneous plane lift of the entire weighted binary solution. The first coefficient is the old line itself. All eleven further coefficients meet the nine prescribed multiplicities. -/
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

abbrev Levels := Fin (11+1)

structure Seed (x : Point K) (w r : Levels → R K) : Prop where
  base : w 0 = X 0
  plane : ∀ i, Planar x i.val (w i) (r i)
  hom : ∀ i, (r i).IsHomogeneous 22
  bridge : Bridge.matched (old x 1 0) 11 (polynomial r)

variable [CharZero K] [IsAlgClosed K]

theorem lift_frames (e : FieldOfDefinition →+* K) (r : Levels → R K)
    (h : ∀ i, (r i).IsHomogeneous 22) (v : r 0 = old (point e) 1 0) :
    ∃ w : Levels → R K, w 0 = X 0 ∧ ∀ i, Planar (point e) i.val (w i) (r i) := by
  have l (i : Levels) : ∃ f, (i = 0 → f = X 0) ∧ Planar (point e) i.val f (r i) := by
    by_cases z : i = 0
    · subst i
      exact ⟨_,fun _ => rfl,by rw [v];exact first _⟩
    obtain ⟨n,q⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using z : i.val ≠ 0)
    rw [q]
    obtain ⟨f,t⟩ := higher e n (h i)
    exact ⟨f,fun k => (z k).elim,t⟩
  choose w t u using l
  exact ⟨w,t 0 rfl,u⟩

theorem seed (e : FieldOfDefinition →+* K) : ∃ w r, Seed (point e) w r := by
  obtain ⟨B,⟨t,_⟩,_⟩ := fast_section e
  obtain ⟨p,l,y⟩ := t.generated
  have a : inner 22 B := y ▸ inner.transformed l (axis_form K) (conic_form K)
  let r := fun i : Levels => B.coeff (exponent i)
  have b : polynomial r = B := expand t.1.1
  have z := leading r
  rw [b,t.2.2] at z
  obtain ⟨w,i,k⟩ := lift_frames e r (fun j => a (exponent j)) z.symm
  exact ⟨w,r,i,k,fun j => a (exponent j),b.symm ▸ t⟩

omit [IsAlgClosed K] in
theorem Seed.same {w r w' r' : Levels → R K} (t : Seed x w r) (h : Seed x w' r') :
    r = r' := by
  have j := t.bridge.single h.bridge
  funext i
  rw [← coeff_poly r i,j,coeff_poly]

end
end EPI.Incidence.Coble.Seam
