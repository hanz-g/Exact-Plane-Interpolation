import EPI.BinaryCoefficient
import Mathlib.Algebra.Polynomial.Derivative

/-! Identification of all four constants and their translates with
P(−a) and the actual polynomial derivative at each of the twenty points. -/
namespace EPI.Sextic.Sample
open Polynomial
set_option autoImplicit false
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

def contacts : List F :=
  [966,832,949,163,277,989,474,33,597,882,336,941,814,551,453,38,409,830,851,867]

theorem roster : contacts = (List.ofFn pairs).flatMap (fun ab => [ab.1,ab.2]) ∧
    contacts.length = 20 ∧ contacts.Nodup := by decide +kernel

def anchor (i : Fin 2) (s : Bool) : ℕ :=
  if i = 0 then (if s then 832 else 966) else (if s then 163 else 949)

def multiplier (i : Fin 2) (s : Bool) : ℕ :=
  if i = 0 then (if s then 704 else 811) else (if s then 526 else 781)

def invDen (i : Fin 2) (s : Bool) : ℕ :=
  if i = 0 then (if s then 90 else 357) else (if s then 519 else 847)

def atBranch (j : Fin 5) (i : Fin 2) (s : Bool) : F := roots j * anchor i s

theorem original : ∀ j i s, atBranch j i s = branches ⟨2*j.val+i.val,by omega⟩ s := by
  decide +kernel

theorem mem_contacts : ∀ j i s, atBranch j i s ∈ contacts := by decide +kernel

noncomputable def P : F[X] :=
  ((contacts : Multiset F).map (fun a => X - C a)).prod

noncomputable def c (a : F) : F :=
  (P.eval (-a) / (2*a*(derivative P).eval a))^2

def value (x : F) := (contacts.map fun a => x-a).prod
def atRoot (x : F) := ((contacts.erase x).map fun a => x-a).prod

theorem value_eq (x : F) : P.eval x = value x := by
  rw [P,eval_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,eval_sub,eval_X,eval_C,Multiset.map_coe,Multiset.prod_coe,value]

theorem derivative_eq {x : F} (hx : x ∈ contacts) : (derivative P).eval x = atRoot x := by
  rw [P,eval_multiset_prod_X_sub_C_derivative (Multiset.mem_coe.mpr hx),
    Multiset.coe_erase,Multiset.map_coe,Multiset.prod_coe,atRoot]

theorem numbers : ∀ j i s,
    let a := atBranch j i s
    value (-a) ≠ 0 ∧ atRoot a ≠ 0 ∧
    (multiplier i s : F) = (value (-a) / (2*a*atRoot a))^2 ∧
    (invDen i s : F) = (value (-a))⁻¹ := by decide +kernel

theorem factors (j i s) :
    (multiplier i s : F) = c (atBranch j i s) ∧
    (invDen i s : F) = (P.eval (-atBranch j i s))⁻¹ := by
  rw [c,value_eq,derivative_eq (mem_contacts j i s)]
  exact (numbers j i s).2.2

theorem factors_base (i s) :
    (multiplier i s : F) = c (anchor i s) ∧
    (invDen i s : F) = (P.eval (-(anchor i s : F)))⁻¹ := by
  simpa only [atBranch,show roots 0 = 1 by decide,one_mul] using factors 0 i s

end EPI.Sextic.Sample
