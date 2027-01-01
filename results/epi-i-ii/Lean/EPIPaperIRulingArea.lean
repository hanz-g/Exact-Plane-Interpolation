import EPIPaperIRulingRayMark

/-! A primitive comparison direction suffices for all incidence tests over rings. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open EPI.Incidence.Coble.Moments
open EPI.PolynomialJet Bridge
variable {e : FieldOfDefinition →+* K} {F : Expansion K 11} {E : Expansion K 1}
variable {a b : K} {γ : Bin K →+* A}

variable {n : ℕ} {d : Fin n → A × A}


theorem area_switch (u v : A × A) : NewtonFrame.area u v = 0 ↔ NewtonFrame.area v u = 0 := by
  rw [NewtonFrame.area,NewtonFrame.area,sub_eq_zero,sub_eq_zero,mul_comm _ v.2,mul_comm _ v.1,eq_comm]

theorem area_chain {u v w : A × A} (p : IsCoprime v.1 v.2) (a : NewtonFrame.area u v = 0)
    (b : NewtonFrame.area v w = 0) : NewtonFrame.area u w = 0 := by
  obtain ⟨r,s,c⟩ := p
  unfold NewtonFrame.area at *
  linear_combination (r*w.1+s*w.2)*a + (r*u.1+s*u.2)*b - (u.1*w.2-u.2*w.1)*c

theorem primitive_pair (i : Face) (x : A) : IsCoprime (leftCoord i x) (rightCoord i x) := by
  cases i
  · exact ⟨1,0,by simp [leftCoord,rightCoord]⟩
  exact ⟨0,1,by simp [leftCoord,rightCoord]⟩

theorem area_map (σ : A →+* B) {u v : A × A} (h : NewtonFrame.area u v = 0) :
    NewtonFrame.area (Prod.map σ σ u) (Prod.map σ σ v) = 0 := by
  simpa only [NewtonFrame.area,Prod.map_fst,Prod.map_snd,map_mul,map_sub,map_zero] using congrArg σ h

def OnFace (v : A × A) := ∃ i x, NewtonFrame.area (leftCoord i x,rightCoord i x) v = 0

theorem on_face {v : A × A} (p : IsUnit v.1 ∨ IsUnit v.2) : OnFace v := by
  rcases p with p|p
  · obtain ⟨x,h,_⟩ := ratio p v.2
    exact ⟨.old,x,by rw [NewtonFrame.area,sub_eq_zero];exact (one_mul _).trans (h.trans (mul_comm _ _))⟩
  obtain ⟨x,h,_⟩ := ratio p v.1
  exact ⟨.bridge,x,by rw [NewtonFrame.area,sub_eq_zero];exact (mul_comm _ _).trans (h.symm.trans (one_mul _).symm)⟩

end
end EPI.Incidence.Coble.RulingPoint
