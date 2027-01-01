import EPIEllipticBinaryComposeJets

/-! Polynomial composition of the input jets suffices even for an arbitrary change of companion. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)

variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

variable {B V : Type*} [Field B] [Algebra B S] [AddCommGroup V] [Module B V]

variable {δ δ' : PowerSeries S}

variable [CharZero K]


theorem entry_congr {z : Rows S n} (h : ∀ i, X^d ∣ x i - y i) :
    Truncated d a u v (reframe δ n x) z ↔ Truncated d a u v (reframe δ n y) z := by
  let I : Ideal (Polynomial (PowerSeries S)) := Ideal.span {Polynomial.C (X^d)}
  let r := Ideal.Quotient.mk I
  have w (j : ℕ) : r (Polynomial.C (fromTop x j)) = r (Polynomial.C (fromTop y j)) := by
    unfold r I
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,← map_sub]
    exact map_dvd Polynomial.C (h _)
  have b : r (aligned a u v (reframe δ n x)) = r (aligned a u v (reframe δ n y)) := by
    simp only [homogeneous_form,map_mul,map_sum,w]
  simp only [Truncated,← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  exact iff_of_eq (congrArg (fun t => r (plain z) = t) b)

theorem suffix_compose {P : Polynomial S} (e : PowerSeries S ≃ₐ[S] PowerSeries S)
    (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d) (b : SmallParam d P)
    (h : X^d ∣ e X - (P : PowerSeries S)) :
    Suffix s p q c d (aligned a u v (reframe δ n (changeParameter e n x))) ↔
      Suffix s p q c d (aligned a u v (reframe δ n (composeRows P d x))) := by
  rw [← suffix_iff s p q c l,← suffix_iff s p q c l]
  exact exists_congr fun z => and_congr_right fun _ => entry_congr (composed_entry e b h x)

end
end EPI.Elliptic.Binary
