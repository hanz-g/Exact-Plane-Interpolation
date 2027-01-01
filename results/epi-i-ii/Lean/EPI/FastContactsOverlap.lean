import EPI.FastContactsRead

/-! The two charts on an exceptional line count exactly the same projective directions and identify no other labels. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {α β γ : Label} {S : Expansion K 11}

variable {T : Family e v q} {P Q : Location K}
variable {i' : Fin 2}

def Same : Location K → Location K → Prop
  | .plane x, .plane y => x = y
  | .above r i z, .above s j w => r = s ∧ Parallel (ray i (z 1)) (ray j (w 1))
  | _, _ => False

theorem Represents.overlap (h : Represents u i z) (g : Represents u i' w) :
    Parallel (ray i (z 1)) (ray i' (w 1)) := by
  obtain ⟨_,a,n,t⟩ := h
  obtain ⟨_,b,_,k⟩ := g
  have p : u ≠ 0 := by rw [t];exact smul_ne_zero n (ray_ne _ _)
  exact (Parallel.of_scale t).symm.trans p (Parallel.of_scale k)

theorem Represents.move_chart (h : Represents u i z)
    (l : Parallel (ray i (z 1)) (ray i' (w 1))) (m : w 0 = 0) : Represents u i' w := by
  obtain ⟨_,a,n,t⟩ := h
  obtain ⟨b,k⟩ := l.scale (ray_ne _ _)
  have s : b ≠ 0 := fun p => ray_ne i (z 1) (by rw [k,p,zero_smul])
  exact ⟨m,a*b,mul_ne_zero n s,by rw [t,k,smul_smul]⟩

theorem anchor_ne (k : Fin 4) (r : Fin 9) (b : Bool) : k.castAdd 18 ≠ Image.label (r,b) :=
  fun h => Sum.inr_ne_inl (original_bijective.1 (show original (.inr k) =
    original (.inl (some r,b)) from congrArg Sum.inr h))

theorem Reads.same (a : Reads e α P) (b : Reads e α Q) : Same P Q := by
  cases P <;> cases Q
  · obtain ⟨i,rfl,rfl⟩ := a
    obtain ⟨j,k,rfl⟩ := b
    have c : i = j := Fin.ext (congrArg (@Fin.val 22) k)
    subst j
    rfl
  · obtain ⟨i,rfl,_⟩ := a
    obtain ⟨v,k,_⟩ := b
    exact (anchor_ne i _ v k).elim
  · obtain ⟨v,rfl,_⟩ := a
    obtain ⟨i,k,_⟩ := b
    exact (anchor_ne i _ v k.symm).elim
  · obtain ⟨v,rfl,m⟩ := a
    obtain ⟨w,k,n⟩ := b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Image.label_inj k)
    exact ⟨rfl,m.overlap n⟩

theorem Reads.transfer (a : Reads e α P) (b : Same P Q) (m : Q.accepted) : Reads e α Q := by
  cases P <;> cases Q
  · change _ = _ at b
    cases b
    exact a
  · contradiction
  · contradiction
  · obtain ⟨rfl,u⟩ := b
    obtain ⟨v,r,t⟩ := a
    exact ⟨v,r,t.move_chart u m⟩

end
end EPI.Incidence.Coble.FastContacts
