import EPIEllipticBinaryTwoForms

/-! Every invertible local frame with prescribed first column gives the three normalized parameters, uniformly on all sections. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₀" => PowerSeries S
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


theorem normalize_frame {r w : B₀} (h : constantCoeff v ≠ 0) (ha : constantCoeff a ≠ 0)
    (e : constantCoeff (r*v-w*u) ≠ 0) (n : ℕ) :
    ∃ A g δ : B₀, constantCoeff A ≠ 0 ∧ constantCoeff g ≠ 0 ∧
      ∀ x : Rows S n, twoForms a (form u v) (form r w) x =
        aligned A (g*u) (g*v) (reframe δ n x) := by
  obtain ⟨k,δ,_,_,z⟩ := split_companion h e
  have b (w : B₀ˣ) : constantCoeff w.val ≠ 0 :=
    isUnit_iff_ne_zero.mp ((w.isUnit).map constantCoeff)
  refine ⟨a*k.val^n,(k⁻¹).val,δ,?_,b _,fun x => ?_⟩
  · rw [map_mul,map_pow]
    exact mul_ne_zero ha (pow_ne_zero _ (b _))
  rw [z,twoForms_align]

theorem normalized_form (a g δ : B₀) (x : Rows S n) :
    aligned a (g*u) (g*v) (reframe δ n x) =
      twoForms a (form (g*u) (g*v)) (form (1+δ*(g*u)) (δ*(g*v))) x := by
  rw [homogeneous_form,twoForms,form,form,map_add,map_one,map_mul Polynomial.C δ,map_mul Polynomial.C δ]
  rw [add_assoc,mul_assoc (Polynomial.C δ),← mul_add]

theorem normalized_det (g δ : B₀) :
    (1+δ*(g*u))*(g*v)-δ*(g*v)*(g*u) = g*v := by ring

end
end EPI.Elliptic.Binary
