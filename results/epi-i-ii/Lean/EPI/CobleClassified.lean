import EPI.CoblePrimePencil

/-! Part I, Lemma 4.2 for the marked plane model. The two distinct positive primes imply the
strict bound on the general fiber. The primitive curve and its neighbour are integral and
unique, and the displayed pencil is free. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open Module EPI.Incidence.Coble.Torsion
variable {q n : ℕ}

variable {L S : Type*} [Field L] [CommRing S] {p : Place S K L}
    {w : Ten → L × L} {e : FieldOfDefinition →+* K}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L]

theorem Primitive.classified (u : Primitive a) (t : MarkedPair p (site (point e)) w)
    (j : StrictBound w) (c : Component w b) (k : 0 < Kdot b) (h : projection b = q • a) :
    q = 1 ∧ PrimePencil w a b := by
  obtain ⟨r,m,d,s⟩ := u.null_prime t j c k h
  rw [r,one_smul] at h
  have i := t.inj (sites_injective e)
  obtain ⟨l,o,n',y,_⟩ := u.geometric e t.dim i
  refine ⟨r,⟨u,h,m,d,c,l,o,n',y,s,t.pencil u s,?_⟩⟩
  obtain ⟨f,x,p'⟩ := u.equation j.toBound i
  obtain ⟨r,a',b'⟩ := c.positive_affine k
  obtain ⟨_,g,l',e'⟩ := u.toNull.adjacent w
  refine ⟨f,r,g,x,p',a',b',l',e',?_⟩
  rw [d] at a'
  exact x.pencil_members i p' u.toNull s a' b' l' e'

theorem Component.classified (t : MarkedPair p (site (point e)) w) (j : StrictBound w)
    (c : Component w b) (k : 0 < Kdot b) (h : norm (projection b) = 0) :
    PrimePencil w (projection b) b := by
  have u := (c.null_prime t j k h).1
  exact (u.classified t j c k (one_smul ℕ _).symm).2

theorem joint_null {m n : Div} {r s : R L}
    (t : MarkedPair p (site (point e)) w)
    (x : Actual w m r) (y : Actual w n s) (u : Prime r) (z : Prime s)
    (x' : 0 < Kdot m) (y' : 0 < Kdot n) (d : m ≠ n)
    (c : Component w b) (k : 0 < Kdot b) (h : norm (projection b) = 0) :
    PrimePencil w (projection b) b :=
  c.classified t (joint_strict ((sample_bound e).transfer t.dim)
    (t.inj (sites_injective e)) x y u z x' y' d) k h

end
end EPI.Incidence.Coble
