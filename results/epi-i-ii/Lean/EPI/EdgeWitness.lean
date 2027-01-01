import EPI.FreeRectangle
import EPI.NegativeRuling

/-! Separate two paired matching polynomials at a single parameter.
In the first evaluation the argument equals the reflected second mark.
In the second evaluation no reflected mark is hit. -/
namespace EPI.Roster.Edge
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

abbrev a : Contact := (0,0,false)
abbrev b : Contact := (0,0,true)

inductive Condition where
  | base
  | first
  | second
  | miss (e : Contact)

def test {S : Type*} [CommRing S] (A D : Contact → S) (t : Condition) :=
  let d := (A a - A b)*D a
  let n := A a + A b
  match t with
  | .base => d
  | .first => d + D a*n
  | .second => d + D b*n
  | .miss e => A b * (d - D b*n) + A e * (d + D b*n)

theorem marked (t : Condition) :
    test (fun e => atBranch e.1 e.2.1 e.2.2)
      (fun e => (multiplier e.2.1 e.2.2 : F)) t ≠ 0 := by
  cases t with
  | miss e => revert e;decide +kernel
  | _ => decide +kernel

theorem test_map {K : Type*} [Field K] (φ : O →+* K) (t : Condition) :
    φ (test point scaleO t) = test (φ ∘ point) (scale (φ ∘ point)) t := by
  cases t <;> simp only [test,map_mul,map_add,map_sub,map_scaleO,Function.comp_apply]

theorem reduce_ne (t : Condition) : reduce (test point scaleO t) ≠ 0 := by
  rw [test_map]
  have A : reduce ∘ point = fun e => atBranch e.1 e.2.1 e.2.2 := funext reduce_point
  have D : scale (reduce ∘ point) = fun e => (multiplier e.2.1 e.2.2 : F) := by
    funext e
    rw [reduced_scale,← (factors _ _ _).1]
  rw [D,A]
  exact marked t

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem nonzero (t : Condition) : test (coords K) (scale (coords K)) t ≠ 0 := by
  change test (embed K ∘ point) (scale (embed K ∘ point)) t ≠ 0
  rw [← test_map]
  exact (map_ne_zero_iff _ (embed_injective K)).mpr (fun h =>
    reduce_ne t (by rw [h,map_zero]))


def argument {S : Type*} [Field S] (A D : Contact → S) (T : S) (e : Contact) :=
  A e * (1-D e*T) / (1+D e*T)

omit [CharZero K] [IsAlgClosed K] in
theorem rational_form (A D : Contact → K) (e : Contact) (n d y : K)
    (hd : d ≠ 0) (hn : d+D e*n ≠ 0) :
    1 + D e * (n/d) ≠ 0 ∧
    argument A D (n/d) e + y = (A e*(d-D e*n)+y*(d+D e*n))/(d+D e*n) := by
  have b : 1+D e*(n/d) = (d+D e*n)/d := by field_simp
  have c : 1-D e*(n/d) = (d-D e*n)/d := by field_simp
  refine ⟨by rw [b];exact div_ne_zero hn hd,?_⟩
  rw [argument,b,c]
  field_simp

theorem exists_parameter :
    ∃ T : K, 1 + scale (coords K) a*T ≠ 0 ∧ 1 + scale (coords K) b*T ≠ 0 ∧
      argument (coords K) (scale (coords K)) T a = -coords K b ∧
      ∀ e, argument (coords K) (scale (coords K)) T b ≠ -coords K e := by
  let A := coords K
  let D := scale A
  let d := (A a-A b)*D a
  let n := A a+A b
  have h : d ≠ 0 := nonzero K .base
  have l : d+D a*n ≠ 0 := nonzero K .first
  have r : d+D b*n ≠ 0 := nonzero K .second
  have x := rational_form K A D a n d (A b) h l
  have y (e : Contact) := rational_form K A D b n d (A e) h r
  refine ⟨n/d,x.1,(y a).1,?_,?_⟩
  · rw [← add_eq_zero_iff_eq_neg]
    refine x.2.trans ?_
    rw [show A a*(d-D a*n)+A b*(d+D a*n) = 0 by unfold d n;ring,zero_div]
  intro e he
  have z := (y e).2.symm.trans (add_eq_zero_iff_eq_neg.mpr he)
  exact div_ne_zero (nonzero K (.miss e)) r z

end
end EPI.Roster.Edge
