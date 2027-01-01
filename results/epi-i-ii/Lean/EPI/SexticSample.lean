import EPI.SexticBounds
import EPI.OrbitRank

/-! The exact branch data from Part I §13.6. Coordinates and
transversality are checked over F₁₀₂₁ before doing any elimination. -/
namespace EPI.Sextic.Sample
open Matrix
set_option autoImplicit false
abbrev F := ZMod 1021
theorem prime : Nat.Prime 1021 := by decide +kernel
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

def roots : Fin 5 → F := ![1,589,676,802,995]
def pairs : Fin 10 → F × F :=
  ![(966,832),(949,163),(277,989),(474,33),(597,882),(336,941),(814,551),(453,38),
    (409,830),(851,867)]
def branches (i : Fin 10) (s : Bool) : F := if s then (pairs i).2 else (pairs i).1

theorem roots_good :
    (∀ j, roots j ^ 5 = 1) ∧ (∀ i j, roots i = roots j → i = j) := by decide +kernel

theorem translates : ∀ i : Fin 5,
    pairs ⟨2*i.val,by omega⟩ = (roots i*966,roots i*832) ∧
    pairs ⟨2*i.val+1,by omega⟩ = (roots i*949,roots i*163) := by decide +kernel

def Clean (c : F) : Prop :=
  (∀ i s, branches i s + c ≠ 0) ∧
  ∀ i s j t, (branches i s+c)^2 = (branches j t+c)^2 → i=j ∧ s=t

theorem clean : Clean 0 ∧ Clean 1 := by unfold Clean;decide +kernel

def f (a : F) : F := a^4 + a⁻¹
def g (a : F) : F := 89*a^3 + (a^2)⁻¹
def df (a : F) : F := 4*a^3 - (a^2)⁻¹
def dg (a : F) : F := 267*a^2 - 2/(a^3)
def image (a : F) := (f a,g a)
def transverse (a b : F) : F := dg a*df b-df a*dg b

theorem representatives : image 966 = (720,591) ∧ image 949 = (980,16) ∧
    transverse 966 832 = 978 ∧ transverse 949 163 = 714 := by decide +kernel

theorem plane_data :
    (∀ i, image (pairs i).1 = image (pairs i).2 ∧ transverse (pairs i).1 (pairs i).2 ≠ 0) ∧
    (∀ i j, image (pairs i).1 = image (pairs j).1 → i=j) := by decide +kernel

def shift (w n : ℕ) : Matrix (Fin 10) (Fin n) F :=
  .of fun i j =>
    let a := (pairs i).1
    let b := (pairs i).2
    (a+1)^(2*j.val) / a^(2*w) - (b+1)^(2*j.val) / b^(2*w)

end EPI.Sextic.Sample
