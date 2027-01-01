import EPI.SexticPlaneRows

/-! Both named centers really occur in the odd index set of (9.1). -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

open Cluster
variable (K : Type*) [Field K] [CharZero K]

def named : Bool ≃ Odd (pair K) where
  toFun b := ⟨b,by cases b; exact ⟨rfl,show 4 ≤ 5 by decide⟩; exact ⟨rfl,le_rfl⟩⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

instance noEven : IsEmpty (Even (pair K)) := by
  constructor
  rintro ⟨b,h⟩
  cases b <;> contradiction

theorem two : Fintype.card (Odd (pair K)) = 2 := (Fintype.card_congr (named K)).symm.trans rfl

theorem cost (i : Odd (pair K)) : capacity (pair K) i = 1 := by
  obtain ⟨b,rfl⟩ := (named K).surjective i
  cases b <;> rfl

variable (S : Finset (Odd (pair K))) (b : Bool)

theorem lowered : lowers (pair K) S b ↔ named K b ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  exact fun e => ⟨⟨named K b,e⟩,rfl⟩

theorem raised : raises (pair K) S ∅ b ↔ named K b ∈ S := by
  rw [raises,← lowered]
  exact or_iff_left fun ⟨x,_⟩ => Finset.notMem_empty _ x.property

theorem raise_at :
    orderAt (pair K) S ∅ ∅ b =
      if named K b ∈ S then (pair K b).orders.up else (pair K b).orders := by
  classical
  simp only [orderAt,lowered,raised,Finset.notMem_empty,ite_false]

theorem lower_at :
    orderAt (pair K) ∅ S ∅ b =
      if named K b ∈ S then (pair K b).orders.down else (pair K b).orders := by
  classical
  simp only [orderAt,lowered,raised,Finset.notMem_empty,ite_false]

end Sextic

end
end EPI.Quartet
