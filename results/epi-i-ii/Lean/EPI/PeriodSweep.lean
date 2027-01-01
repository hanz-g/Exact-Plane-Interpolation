import Mathlib.Data.Nat.Basic

/-! Paper I §10.4. A two-term recurrence, one comparison threshold for both signs and all exponents. No native evaluation is used. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
namespace Residue

def modulus : ℕ := 19004963774880799438801
def sample : ℕ := 4127729643472177390293
def recip : ℕ := 7997655404707249786911
def mult : ℕ := 15561699356313298234864
def factor : ℕ := 12299358609034399944523
def center : ℕ := 5593753443188000450245
def cap : ℕ := 25000010000001
def s₂ : ℕ := 13411210331692798988557
def s₃ : ℕ := 16172332348603008907071

theorem modulus_eq : modulus = 13^20 := by decide +kernel
theorem cap_eq : cap = (5*1000000+1)^2 := by decide +kernel

def ok (x : ℕ) :=
  cap < (center+x)%modulus && cap < (center+modulus-x)%modulus

def step (a b : ℕ) := (mult*b+modulus-a)%modulus

/-- A segment starts at two consecutive residues. Check both signs on
the second coordinate and continue through exactly n terms. At the end
check both coordinates for the next segment. -/
def sweep : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, x, y => a == x && b == y
  | n+1, a, b, x, y => ok b && sweep n b (step a b) x y

inductive Chain : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | block {n a b x y : ℕ} (h : sweep n a b x y = true) : Chain n a b x y
  | join {n m a b x y u v : ℕ} (l : Chain n a b x y) (r : Chain m x y u v) :
      Chain (n+m) a b u v

end Residue

end
end EPI.Period
