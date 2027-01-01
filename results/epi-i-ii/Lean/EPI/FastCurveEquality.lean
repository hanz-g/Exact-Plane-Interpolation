import EPI.FastCurvePropagate

/-! On the line-free side equality forces the empty subset and the zero class. Consequently the two necessary counts cannot coexist in any proper split. -/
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
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable [CharZero K] [IsAlgClosed K]

theorem Setup.empty (u : Setup arc e F v' j' f f')
    (r : Shape a n 0 S) (b : SpecializesTo π v' a (affine F ^ n))
    (h : S.card ≤ n) : a = 0 := by
  obtain ⟨p,g,l⟩ := b
  have y := u.constraints r g (by rw [pow_zero,one_mul];exact l)
  have d : S.card = n := by omega
  obtain ⟨W,Z,v,w,t⟩ := y.2 (by omega)
  have z := generated_cut e u.aligned w t d
  obtain ⟨Q,y₁,q⟩ := z.trace
  rw [leading] at q
  have l₀ := (t 0).2
  rw [v,pow_zero,pow_zero,mul_one,map_one,mul_one,Fin.val_zero,pow_zero,one_mul] at l₀
  have a₁ := no_cut (opens e) (point_solves e) y₁ ((inc_inj l₀).trans q)
  rw [a₁,card_empty] at d
  rw [a₁,← d] at r
  exact r.empty

theorem Setup.no_split (u : Setup arc e F v' j' f f')
    (i : Effective v' a) (b : Effective v' a') (t : fast = a+a')
    (l : Pieces π v' (affine F) a a') : a = 0 := by
  obtain ⟨m,n,v,y,w⟩ := l
  obtain ⟨S,r,g⟩ := distribute u.marks t i b v (affine_sextic e u.equation).1
    (coordinate_actual e) y w
  obtain ⟨q,h,j⟩ := w
  have l := (u.constraints g h (by rw [pow_one];exact j)).1
  rw [Finset.card_compl,Fintype.card_fin] at l
  apply u.empty r y
  have c := card_le_univ S
  rw [Fintype.card_fin] at c
  omega

end
end EPI.Incidence.Coble.FastCurve
