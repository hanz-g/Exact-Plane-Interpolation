import EPIPaperICommonNodeFrameTargets
import Mathlib.Algebra.Polynomial.Taylor
import EPIPaperICommonInterpolationNormalization

/-! I, §7.5. Simultaneous primitive descent of actual Taylor expansions through both twisted nodes, and a prescribed third jet. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Use actual Taylor expansions in the chosen affine coordinate at both branches of the node. -/
namespace NodeFrame
open Polynomial
variable {s : NodeFrame K Bool} {a b : Bool → K} {x y : K} {p q : Polynomial K}

def germs (p q : Polynomial K) (x : K) (i : Bool) : PowerSeries K :=
  if i then (taylor x q : Polynomial K) else (taylor x p : Polynomial K)

theorem constant_germs (h : p.eval x = a false ∧ q.eval x = a true) (i : Bool) :
    (germs p q x i).constantCoeff = a i := by
  cases i <;> simp [germs,Polynomial.constantCoeff_coe,taylor_coeff_zero,h]

def PrimitiveAt (s : NodeFrame K Bool) (x y : K) (p q : Polynomial K) : Prop :=
  ∃! v, s.OnNode (germs p q x) (germs p q y) v ∧ ∃ i, IsUnit (v i)

theorem Targets.primitiveAt (t : s.Targets a b)
    (l : p.eval x = a false ∧ q.eval x = a true)
    (r : p.eval y = b false ∧ q.eval y = b true) :
    s.PrimitiveAt x y p q :=
  t.2.2 _ _ (constant_germs l) (constant_germs r)

end NodeFrame
end

section
/-! Each of the two nodes needs just one invariant position, not a chosen compatible pair of target values. -/
namespace NodeFrame
variable (s t : NodeFrame K Bool)

theorem four_targets (hs : ∃ j, s.R j = 0) (ht : ∃ j, t.R j = 0) :
    ∃ v : Fin 4 → Bool → K,
      (∀ i, v i false ≠ 0 ∨ v i true ≠ 0) ∧ s.Targets (v 0) (v 1) ∧
      t.Targets (v 2) (v 3) := by
  obtain ⟨a,b,p⟩ := s.choose_targets hs
  obtain ⟨c,d,q⟩ := t.choose_targets ht
  have e (z : Bool → K) (h : ∃ i, z i ≠ 0) : z false ≠ 0 ∨ z true ≠ 0 := by
    rcases h with ⟨_|_,k⟩
    · exact Or.inl k
    · exact Or.inr k
  refine ⟨![a,b,c,d],?_,p,q⟩
  intro i
  fin_cases i
  · exact e a p.1
  · exact e b p.2.1
  · exact e c q.1
  · exact e d q.2.1

end NodeFrame
end

section
/-! A single coprime pair handles arbitrary unit frames at the two twisted nodes, and an independent third jet on the smooth locus. -/
namespace NodeFrame
variable (s t : NodeFrame K Bool)
open Polynomial EPI.FastChain.Interpolation
variable {e : ℕ} {a b : Polynomial K}

def Both (x : Option (Fin 4) → K) (f g : Polynomial K) : Prop :=
  s.PrimitiveAt (x (some 0)) (x (some 1)) f g ∧ t.PrimitiveAt (x (some 2)) (x (some 3)) f g

theorem interpolate [Infinite K] (hs : ∃ j, s.R j = 0) (ht : ∃ j, t.R j = 0)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (z : a.eval (x none) ≠ 0 ∨ b.eval (x none) ≠ 0) (hd : 7 ≤ d) (he : 7 ≤ e) :
    ∃ f g : Polynomial K, Generating d e f g ∧
      (X - C (x none)) ^ 3 ∣ f - a ∧ (X - C (x none)) ^ 3 ∣ g - b ∧
      s.Both t x f g := by
  obtain ⟨v,u,p,q⟩ := s.four_targets t hs ht
  obtain ⟨f,g,l,r,w,h⟩ := normalization x inj (fun i => v i false) (fun i => v i true)
    u z hd he
  exact ⟨f,g,l,r,w,p.primitiveAt (h 0) (h 1),q.primitiveAt (h 2) (h 3)⟩

end NodeFrame
end

end
end EPI.Incidence.Coble.TwistedNode
