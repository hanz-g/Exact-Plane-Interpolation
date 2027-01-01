import EPIEllipticJetVanishing

/-! The raw theta jet space is independent of the balanced auxiliary rows. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {a c : ℤ → ℤ → S} {i : Index n l}

open Module LinearMap
variable [TopologicalSpace S] [IsTopologicalRing S] {r : ℕ → ℤ}

def theta (n : ℕ) (h N : ℤ) (r : ℕ → ℤ) (T R P : Sˣ) (ξ : S) :
    Submodule S (ℤ → ℤ → S) where
  carrier := {c | c ∈ solutions n h N T R ∧ Vanish n N r P ξ c}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,?_⟩
    intro j _ k _
    exact (hasSum_zero (α:=S) (β:=ℤ × ℕ)).congr_fun fun e => by simp [rawRow]
  add_mem' := by
    rintro c a ⟨g,u⟩ ⟨s,t⟩
    refine ⟨(solutions n h N T R).add_mem g s,?_⟩
    intro j y k v
    have q := (u j y k v).add (t j y k v)
    rw [zero_add] at q
    exact q.congr_fun fun e => by simp [rawRow,mul_add,add_mul]
  smul_mem' := by
    rintro x c ⟨g,u⟩
    refine ⟨(solutions n h N T R).smul_mem x g,?_⟩
    intro j y k v
    have q := (u j y k v).mul_left x
    rw [mul_zero] at q
    exact q.congr_fun fun e => by simp [rawRow]; ring

variable [TopologicalSpace K] [T2Space S]

theorem record_equivalence (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (hf : Continuous f) (t : f X = T.val) (w : unitMap f L = R*P^h)
    (ξ : PowerSeries K) (r : ℕ → ℤ) :
    Nonempty (theta n h N r T R P (f ξ) ≃ₗ[S] ker (table n h N l r L ξ f)) := by
  have inj := record_bijective b p m T R P
  let A := theta n h N r T R P (f ξ)
  let U := table n h N l r L ξ f
  let V := record n h N l T P
  let F := (V.comp A.subtype).codRestrict (ker U) fun c => mem_ker.mpr
    ((vanish_iff b p m hf t w (c:=c.val) c.property.1 ξ r).mp c.property.2)
  refine ⟨LinearEquiv.ofBijective F ⟨?_,?_⟩⟩
  · intro x y e
    have g : (⟨x.val,x.property.1⟩ : solutions n h N T R) =
        ⟨y.val,y.property.1⟩ := inj.1 (congrArg Subtype.val e)
    exact Subtype.ext (congrArg (fun a : solutions n h N T R => a.val) g)
  intro a
  obtain ⟨c,y⟩ := inj.2 a.val
  have q : V c.val = a.val := y
  have z := (vanish_iff b p m hf t w (c:=c.val) c.property ξ r).mpr
    (show U (V c.val) = 0 by rw [q]; exact mem_ker.mp a.property)
  exact ⟨⟨c.val,c.property,z⟩,Subtype.ext q⟩

end
end EPI.Elliptic
