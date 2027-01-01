import EPI.SeamDirect

/-! Normalizing a Laurent vector over the power series ring without requiring the original special kernel to be one-dimensional. -/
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
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {M : Type*} [Field M]

theorem common_pivot (A : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
    [Algebra A M] [IsFractionRing A M] (z : ι → M) (k : ι) (h : z k ≠ 0)
    (s : Finset ι) : ∃ i, z i ≠ 0 ∧ ∀ j ∈ s, ∃ b : A, algebraMap A M b * z i = z j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k,h,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨i,p,a⟩ := ih
    have extend {k : ι} (t : (∃ r : A, algebraMap A M r * z k = z j) ∧
        ∀ m ∈ s, ∃ r : A, algebraMap A M r * z k = z m) :
        ∀ m ∈ insert j s, ∃ r : A, algebraMap A M r * z k = z m := by
      intro m l
      rcases mem_insert.mp l with rfl|l
      · exact t.1
      exact t.2 m l
    rcases ValuationRing.isInteger_or_isInteger A (z j / z i) with ⟨r,u⟩|⟨r,u⟩
    · have b : algebraMap A M r * z i = z j := by rw [u,div_mul_cancel₀ _ p]
      exact ⟨i,p,extend ⟨⟨r,b⟩,a⟩⟩
    by_cases t : z j = 0
    · exact ⟨i,p,extend ⟨⟨0,by rw [map_zero,zero_mul,t]⟩,a⟩⟩
    have d : algebraMap A M r * z j = z i := by rw [u,inv_div,div_mul_cancel₀ _ t]
    refine ⟨j,t,extend ⟨⟨1,by simp⟩,?_⟩⟩
    intro k l
    obtain ⟨b,v⟩ := a k l
    exact ⟨b*r,by rw [map_mul,mul_assoc,d,v]⟩

theorem primitive_vector [Fintype ι] (z : ι → Laurent K) (q : z ≠ 0) :
    ∃ d : Laurent K, ∃ x : ι → PowerSeries K,
      (∀ i, algebraMap _ _ (x i) = d * z i) ∧ (∃ k, x k = 1) := by
  obtain ⟨k,l⟩ := Function.ne_iff.mp q
  obtain ⟨i,w,b⟩ := common_pivot (PowerSeries K) z k l univ
  choose x h using fun j => b j (mem_univ j)
  refine ⟨(z i)⁻¹,x,fun j => ?_,i,?_⟩
  · rw [← h j,mul_left_comm,inv_mul_cancel₀ w,mul_one]
  apply laurent_inj
  exact mul_right_cancel₀ w (by rw [h,map_one,one_mul])

end
end EPI.Incidence.Coble.FastCurve
