import EPI.FastCurveWalk

/-! A matched trace supported on pairs of branches of the old nodes cannot vanish at any of them. The two line contacts at the starts of the walks suffice. -/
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

theorem cut_all (x : Point K) : cut x univ = Cusp.finite x := by
  rw [← product_linear,Fintype.prod_prod_type]
  rfl

theorem cut_avoid (o : Marked.Open x) (S : Finset (Fin 9)) (i : Fin 4) :
    Bridge.atPair (contact x (i.castAdd 18)) 1 (cut x S) ≠ 0 := by
  have k : cut x S * cut x Sᶜ = Cusp.finite x := by
    rw [← cut_all]
    exact prod_mul_prod_compl S _
  intro h
  exact finite_avoid o i (by rw [← k,map_mul,h,zero_mul])

theorem closed_edges (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (p : q.IsHomogeneous n) (y : cut x S = Bridge.trace (axis K) (conic K) q) :
    ConstantOnEdges (fun i => Bridge.atPair (contact x i) 1 (cut x S) = 0) := by
  constructor
  · intro i
    apply propext
    dsimp only
    rw [y,weighted_trace p _ (o.nonzero _),weighted_trace p _ (o.nonzero _),
      ← change_side l o]
    simp [parameters,mul_eq_zero,o.nonzero]
  intro i
  exact propext ((cut_zero o S (i,false)).trans (cut_zero o S (i,true)).symm)

theorem no_cut (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (p : q.IsHomogeneous n) (y : cut x S = Bridge.trace (axis K) (conic K) q) :
    S = ∅ := by
  have t := propagate (closed_edges o l p y) (eq_false (cut_avoid o S 0)) (eq_false (cut_avoid o S 1))
  apply eq_empty_iff_forall_notMem.mpr
  intro i b
  have d := (cut_zero o S (i,false)).mpr b
  exact Eq.mp (t (Image.label (i,false))) d

end
end EPI.Incidence.Coble.FastCurve
