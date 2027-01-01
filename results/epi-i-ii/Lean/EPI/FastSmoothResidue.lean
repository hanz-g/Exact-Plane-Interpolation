import EPI.FastSmoothScale

/-! Coefficient specialization of the binary fiber, its polar and the differential of its coefficients. Normalized critical equations pass to the residue field. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {r₁ : Bin K} {r₂ : Bin L} {α : Fin (m+1) → K} {β : Fin (m+1) → L}

theorem pair_link (l : Linked π r₁ r₂) (p : Related π a x) (q : Related π b y) :
    Related π (atPair a b r₁) (atPair x y r₂) := by
  refine l.val (u:=![a,b]) (U:=![x,y]) (fun i => ?_)
  fin_cases i
  · exact p
  exact q

theorem binary_link (l : ∀ i, Related π (α i) (β i)) :
    Linked π (Seam.polynomial α) (Seam.polynomial β) := by
  choose c h k using l
  refine ⟨Seam.polynomial c,?_,?_⟩ <;>
    simp only [Seam.polynomial,binary_monomial,map_sum,map_mul,map_pow,map_X,map_C,h,k]

structure DataAt (π : Place A K L) (u : Fin n → K) (U : Fin n → L)
    (f : H n K) (g : H n L) (D : Fin (m+1) → H n K) (E : Fin (m+1) → H n L) : Prop where
  coord : At π u U
  base : Linked π f g
  terms : ∀ i, Linked π (D i) (E i)

variable {T : L}

theorem DataAt.binary (p : DataAt π u U f g D E) : Linked π (fiberAt u D) (fiberAt U E) :=
  binary_link fun i => (p.terms i).val p.coord

theorem DataAt.coeff_diff (p : DataAt π u U f g D E) (i : Fin n) :
    Linked π (along u D i) (along U E i) :=
  binary_link fun j => ((p.terms j).partialAt i).val p.coord

theorem DataAt.specialize (p : DataAt π u U f g D E) (r : Related π t T)
    (i : Related π a x) (j : Related π b y) (l : Scaled U g E T x y) :
    Scaled u f D t a b :=
  ⟨specializes_zero (pair_link p.binary i j) l.root,fun k => specializes_zero
    ((r.mul (pair_link (p.coeff_diff k) i j)).add
      (((p.base.partialAt k).val p.coord).mul (pair_link (p.binary.partialAt 0) i j)))
    (l.gradient k)⟩

end
end EPI.Incidence.Coble.FastSmooth
