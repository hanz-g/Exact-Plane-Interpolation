import EPI.SeamCenterMeetPull

/-! The disjointness test is independent of the choice of common lift of the central sextic. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

def Apart (D : Expansion K 11) (E : Expansion K 1) (z : Fin 2 → K) :=
  ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → hit D z a b → hit E z a b → False

theorem rebase (d : residualBase D ≠ 0) (m : E.base = D.base)
    (n : E'.base = D'.base) (f : residualBase D' = residualBase D)
    (c : genericOf D' = genericOf D) (s : genericOf E' = genericOf E)
    (e : eval z (residualBase D) = 0) (p : Apart D' E' z) : Apart D E z := by
  obtain ⟨g,k⟩ := SlowContacts.divide_parameter f
  have h := MvPolynomial.map_injective (genericMap K) (generic_inj K)
    (show MvPolynomial.map (genericMap K) (whole D') = _ from c)
  have t := MvPolynomial.map_injective (genericMap K) (generic_inj K)
    (show MvPolynomial.map (genericMap K) (whole E') = _ from s)
  have b : residualBase E = residualBase D := by rw [residualBase,m];rfl
  intro a v u r w
  apply p (a + residue z g*v) v _ (transfer d k h e r)
  · exact transfer (by rw [b];exact d) (by rw [n,m];exact k) t (by rw [b];exact e) w
  by_cases o : v = 0
  · subst v
    simpa using u
  exact .inr o

theorem cut_test (h : atPair 0 1 (fiberAt z (residualRows D)) ≠ 0)
    (t : residualRows E 0 = 1) (p : residualRows E 1 = 0) : Apart D E z := by
  intro a b n r s
  unfold hit at r s
  change atPair a b (fiberAt z (SlowContacts.layers E)) = 0 at s
  rw [SlowContacts.degree_one,show SlowContacts.layers E = residualRows E from rfl,
    t,p,map_one,map_zero,one_mul,zero_mul,add_zero] at s
  subst a
  have q := n.resolve_left (not_not.mpr rfl)
  have x := Bridge.pair_scale (fiber_degree z (residualRows D)) b 0 1
  rw [mul_zero,mul_one,r] at x
  exact mul_ne_zero (pow_ne_zero _ q) h x.symm

end
end EPI.Incidence.Coble.CenterMeet
