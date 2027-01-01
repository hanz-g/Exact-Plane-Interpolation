import EPI.FastCurveOrders

/-! The two branches selected by each loss of multiplicity. Their product records the subset of the nine remaining marks. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}

def cut (x : Point K) (S : Finset (Fin 9)) : Bin K :=
  ∏ i ∈ S, ∏ b : Bool, linear x (i,b)

theorem cut_hom (x : Point K) (S : Finset (Fin 9)) :
    (cut x S).IsHomogeneous (2*S.card) := by
  have u (i : Fin 9) : (∏ b : Bool, linear x (i,b)).IsHomogeneous 2 := by
    rw [Fintype.prod_bool]
    exact (linear_vanish _).mul (linear_vanish _)
  have l := IsHomogeneous.prod S (fun i => ∏ b : Bool, linear x (i,b)) (fun _ => 2)
    (fun i _ => u i)
  simpa [cut,Nat.mul_comm] using l

theorem cut_ne (x : Point K) (S : Finset (Fin 9)) : cut x S ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => (Cusp.prime x _).ne_zero

theorem cut_divides (x : Point K) (h : i ∈ S) (b : Bool) : linear x (i,b) ∣ cut x S :=
  (dvd_prod_of_mem (fun y => Cusp.linear x (i,y)) (mem_univ b)).trans
    (dvd_prod_of_mem (fun k => ∏ y : Bool, Cusp.linear x (k,y)) h)

theorem cut_zero (o : Marked.Open x) (S : Finset (Fin 9)) (z : Pairs) :
    eval (spot x z) (cut x S) = 0 ↔ z.1 ∈ S := by
  constructor
  · intro t
    by_contra h
    rw [cut,map_prod] at t
    apply (prod_ne_zero_iff.mpr ?_) t
    intro i y
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun b _ => Cusp.distinct o fun a =>
      h (by rw [a];exact y)
  intro h
  have b := map_dvd (eval (spot x z)) (cut_divides x h z.2)
  rw [Prod.mk.eta,Cusp.linear,vanish_self,zero_dvd_iff] at b
  exact b

end
end EPI.Incidence.Coble.FastCurve
