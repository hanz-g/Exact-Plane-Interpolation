import EPI.FastCurveIntegral

/-! A nontrivial kernel over the geometric generic field already contains an integral vector with nonzero residue. -/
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

def fieldPlace (φ : K →+* L) : Place K K L where
  special := RingHom.id _
  generic := φ
  onto := Function.surjective_id
  inj := φ.injective
  unit _ h := isUnit_iff_ne_zero.mpr h

theorem descend {τ : Type*} [Fintype ι] [Fintype τ]
    {P : Matrix τ ι K} {Q : Matrix τ ι L} (z : Entries (fieldPlace φ) P Q)
    (r : ∃ x ≠ 0, Q.mulVec x = 0) : ∃ y ≠ 0, P.mulVec y = 0 := by
  obtain ⟨x,h,b⟩ := r
  by_contra! k
  have l : Function.Injective P.mulVec := by
    intro a b t
    by_contra j
    exact k (a-b) (sub_ne_zero.mpr j) (by rw [mulVec_sub,t,sub_self])
  exact h (z.injective l (by rw [b,mulVec_zero]))

theorem geometric_kernel {τ : Type*} [Fintype ι] [Fintype τ]
    {P : Matrix τ ι K} {Q : Matrix τ ι (Geometric K)} (z : Entries (standard K) P Q)
    (r : ∃ x ≠ 0, Q.mulVec x = 0) :
    ∃ (a : ι → K) (b : ι → Geometric K), a ≠ 0 ∧
      Q.mulVec b = 0 ∧ ∀ i, Related (standard K) (a i) (b i) := by
  choose t _ h using fun i j => z i j
  let φ := algebraMap (Laurent K) (Geometric K)
  let ψ := algebraMap (PowerSeries K) (Laurent K)
  let V : Matrix τ ι (Laurent K) := Matrix.of fun i j => ψ (t i j)
  have m : Entries (fieldPlace φ) V Q := fun i j => ⟨_,rfl,h i j⟩
  obtain ⟨w,y,q⟩ := descend m r
  obtain ⟨c,x,l,k,u⟩ := primitive_vector w y
  have e : V.mulVec (c • w) = 0 := by rw [mulVec_smul,q,smul_zero]
  have f (i) : Related (fieldPlace φ) ((c • w) i) (genericMap K (x i)) :=
    ⟨ψ (x i),l i,rfl⟩
  refine ⟨PowerSeries.constantCoeff ∘ x,genericMap K ∘ x,?_,?_,fun i => ⟨x i,rfl,rfl⟩⟩
  · intro d
    have b := congrFun d k
    simp [u] at b
  funext i
  have t := m.applyVec f i
  rw [e,Pi.zero_apply] at t
  obtain ⟨a,b,d⟩ := t
  change a = 0 at b
  change φ a = _ at d
  rw [b,map_zero] at d
  exact d.symm

end
end EPI.Incidence.Coble.FastCurve
