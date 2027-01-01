import EPI.VaryTrace
import EPI.VarySimple

/-! Lift the twelve plane representatives, fixing the initial line. The residual traces specialize without a choice of denominator on the generic fiber. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}


structure MovingStack (π : Place S K L) (x' : Point L) (w r : Levels → R K)
    (w' r' : Levels → R L) : Prop where
  first : w' 0 = X 0
  planes : ∀ i, Planar x' i.val (w' i) (r' i)
  hom : ∀ i, (r' i).IsHomogeneous 22
  planes_rel : ∀ i, Coeff π (w i) (w' i)
  traces_rel : ∀ i, Coeff π (r i) (r' i)

theorem lift_stack [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (t : ChartPair π (point e) x') (s : Unpaired x') (b : Seed (point e) w r) :
    ∃ w' r', MovingStack π x' w r w' r' := by
  have l (i : Levels) : ∃ p q : R L, (i = 0 → p = X 0) ∧ Planar x' i.val p q ∧
      q.IsHomogeneous 22 ∧ Coeff π (w i) p := by
    by_cases h : i = 0
    · subst i
      exact ⟨_,_,fun _ => rfl,Seam.first x',old_hom _ _ _,by rw [b.base];exact variable_rel _ _⟩
    obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using h : i.val ≠ 0)
    have j := (b.plane i).1
    rw [k] at j ⊢
    obtain ⟨p,v,d⟩ := lift_simple t j
    obtain ⟨q,g,a⟩ := (family t s).planar v
    exact ⟨p,q,fun z => (h z).elim,g,a,d⟩
  choose w' r' a h g f using l
  exact ⟨w',r',a 0 rfl,h,g,f,fun i => trace_coeff t (opens e) (f i) (b.plane i) (h i)⟩

theorem MovingStack.simple (t : MovingStack π x' w r w' r') (i) :
    w' i ∈ markedIdeal (0,0) ^ 1 := by
  have a := first_order (t.planes i).1
  rwa [first_site] at a

theorem MovingStack.line (t : MovingStack π x' w r w' r') : r' 0 = old x' 1 0 := by
  have b := t.planes 0
  rw [t.first] at b
  exact b.unique (Seam.first x')

end
end EPI.Incidence.Coble.Deform
