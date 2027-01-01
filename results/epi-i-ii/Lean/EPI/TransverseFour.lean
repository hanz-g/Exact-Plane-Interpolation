import EPI.TransverseLine

/-! Realize arbitrary motions of any four marks within the kernel of the joint obstruction map, one mark at a time. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {i j₀ k l₀ : Ten} {p₁ : K × K} {ℓ : R K}
variable {τ : Fin 4 ↪ Ten}

abbrev Four (K : Type*) := Fin 4 → Vec K

def readFour (K : Type*) [Field K] (τ : Fin 4 ↪ Ten) : Motion K →ₗ[K] Four K where
  toFun dx i := dx (τ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem labels (i : Fin 4) : ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧
    j ≠ l ∧ k ≠ l ∧ ∀ r, r = i ∨ r = j ∨ r = k ∨ r = l := by
  revert i
  decide +kernel

theorem single_motion (o : general v) (b : f ∈ sections v fast) (h : p ∈ sections v slow)
    (τ : Fin 4 ↪ Ten) (i : Fin 4) (u : Vec K) :
    ∃ dx, jointMap v f p dx = 0 ∧ readFour K τ dx = Pi.single i u := by
  obtain ⟨j,k,l,a,c,d,e,g,t,r⟩ := labels i
  have ar {i j k : Fin 4} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      area v (τ i) (τ j) (τ k) ≠ 0 :=
    o (τ.injective.ne a) (τ.injective.ne b) (τ.injective.ne c)
  let U := toward v (τ i) (τ j) (τ k) (τ l)
  let V := toward v (τ i) (τ k) (τ j) (τ l)
  obtain ⟨x,y,q⟩ := span_two (ar a c e) u
  have z (a b' c' : Ten) : jointMap v f p (toward v (τ i) a b' c') = 0 :=
    Prod.ext (toward_invisible b (by decide) ..) (toward_invisible h (by decide) ..)
  refine ⟨x • U + y • V,?_,?_⟩
  · rw [map_add,map_smul,map_smul,show jointMap v f p U = 0 from z _ _ _,
      show jointMap v f p V = 0 from z _ _ _,smul_zero,smul_zero,add_zero]
  have s := toward_still v (τ i) (τ j) (τ k) (τ l)
  have w := toward_still v (τ i) (τ k) (τ j) (τ l)
  funext m
  change x • U (τ m) + y • V (τ m) = _
  unfold U V
  rcases r m with rfl|rfl|rfl|rfl
  · rw [Pi.single_eq_same,toward_moves (ar t c.symm d.symm),toward_moves (ar g a.symm d.symm)]
    exact q
  · rw [Pi.single_eq_of_ne a.symm,s.1,w.2.1,smul_zero,smul_zero,add_zero]
  · rw [Pi.single_eq_of_ne c.symm,s.2.1,w.1,smul_zero,smul_zero,add_zero]
  rw [Pi.single_eq_of_ne d.symm,s.2.2,w.2.2,smul_zero,smul_zero,add_zero]

end
end EPI.Incidence.Coble.Transverse
