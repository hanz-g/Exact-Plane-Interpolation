import EPI.MomentPoles
import EPI.MiddleRoster

/-! Compact integer comparison of the two histograms. This module defines the finite check and verifies only its coverage and cardinalities. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

namespace One

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pack f i + (1 <<< (12*f i))

def counts (x : ℕ) (i : ℕ) := (x >>> (12*i)) % 4095

def compareAll (x y : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (decide (counts x i ≤ counts y i) &&
      decide (counts y (i+1) ≤ counts x i)) && compareAll x y i

def comparePacks (a b : ℕ) (f g : ℕ → ℕ) :=
  let x := pack f a
  let y := pack g a
  (x >>> (12*b)) == 0 && (y >>> (12*b)) == 0 && counts y 1 == a && compareAll x y b


def liftAt (m : ℕ) : ℕ :=
  if m == 13945 || m == 14093 || m == 14216 || m == 28938 || m == 29924 then 0 else 1

def h (r : Row) := r.sig.toNat*r.n/(2*r.den.toNat)+2

def offset (r : Row) : ℤ := (h r:ℤ) - ((liftAt r.m*r.n/2:ℕ):ℤ)

def startB (r : Row) : ℤ :=
  2*r.den*offset r+liftAt r.m*(r.n:ℤ)*r.den-r.sig*r.n

def startF (r : Row) : ℤ := 2*r.den*r.n+r.den-r.lam*r.n

def sample (d v w n i : ℕ) :=
  (v+2*w*i-(if 2*i<n then 1 else 0))/(2*d)

def B (r : Row) := sample r.den.toNat (startB r).toNat r.sig.toNat r.n

def F (r : Row) := sample r.den.toNat (startF r).toNat r.lam.toNat r.n

def Y (r : Row) (i : ℕ) :=
  B r i + (r.b - r.q*(r.a-i)/r.p) + 212*r.m+1-(67*r.d+3*r.n+i+F r i)

def valid (r : Row) :=
  decide (0 < r.a ∧ r.a < 4095 ∧ 2 ∣ r.a ∧ r.Slopes ∧ 0 < startB r ∧ 0 < startF r) &&
    comparePacks r.a (2*h r+2) (B r) (Y r)

def branch (r : Row) := !r.skip && liftAt r.m == 0

def verifyAll (lo hi n z k t : ℕ) (rs : List Row) : Bool :=
  scan hi lo rs && decide (lo ≤ hi ∧ rs.length = n ∧ rs.countP Row.skip = z ∧
    rs.countP branch = k ∧ (rs.map Row.a).sum = t) &&
    rs.all (fun r => r.skip || valid r)

def Done (lo hi n z k t : ℕ) : Prop :=
  lo ≤ hi ∧ ∃ rs, Roster lo hi rs ∧ rs.length = n ∧ rs.countP Row.skip = z ∧
    rs.countP branch = k ∧ (rs.map Row.a).sum = t ∧
    ∀ r ∈ rs, r.skip = false → valid r = true

variable {lo mid hi n z k t n' z' k' t' : ℕ}

theorem done (rs : List Row) (p : verifyAll lo hi n z k t rs = true) :
    Done lo hi n z k t := by
  simp only [verifyAll,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨r,a,b,c,d,e⟩,u⟩ := p
  refine ⟨a,rs,verify r,b,c,d,e,?_⟩
  intro x i w
  simpa only [w,Bool.false_or] using List.all_eq_true.mp u x i

theorem Done.add (a : Done lo mid n z k t) (b : Done mid hi n' z' k' t') :
    Done lo hi (n+n') (z+z') (k+k') (t+t') := by
  obtain ⟨u,rs,r,h,i,j,f,g⟩ := a
  obtain ⟨v,xs,s,h',i',j',f',g'⟩ := b
  refine ⟨u.trans v,rs++xs,r.join s u v,?_⟩
  simp only [List.length_append,List.countP_append,List.map_append,List.sum_append,
    h,i,j,f,h',i',j',f',true_and]
  intro x e
  exact (List.mem_append.mp e).elim (g x) (g' x)

end One

end
end EPI.Tail.Middle
