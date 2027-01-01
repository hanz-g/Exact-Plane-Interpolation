import BiranIIInverseChart
import BiranIIEtaleSection

/-! One simultaneous very general locus for countably many finite
    gluing problems on a fixed affine open, with moving outer sections
    and orders and with arbitrary chosen collision centres. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} [Field K] [Uncountable K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [IsDomain A] [Algebra.FiniteType K A]
  {ι δ : Type*} [Fintype ι] [Countable δ] [Nonempty δ]

theorem affine_common (G : δ → (ι → A →ₐ[K] K) → Prop)
    (g : ∀ d, principalOn (chartEval (fun p : A →ₐ[K] K => p)) (G d)) :
    ∃ y, ∀ d, G d y :=
  common_principal _ affine_avoids G g

variable {L : Type*} [Field L] [Algebra K L] [Algebra A L]
  [IsFractionRing A L] [IsScalarTower K A L]

def above (W : Submodule K L) (n : ι → ℕ) (x : ι → A →ₐ[K] K) : ℤ :=
  finrank K (upstairs (fun p : A →ₐ[K] K => p) W n x)

def testAbove (W : Submodule K L) (p : A →ₐ[K] K) (j : ℕ) : ℤ :=
  above W (fun _ : Unit => j) (fun _ => p)

variable [CharZero K] [Nonempty ι] [IsNoetherianRing A] [IsIntegrallyClosed A]

theorem many_affine {a b : A} (e : etaleCoordinates K a b)
    (W : δ → Submodule K L) (hf : ∀ d, FiniteDimensional K (oldSpace (A := A) (W d)))
    (p : δ → A →ₐ[K] K) (n : δ → ι → ℕ) (k : δ → ℕ) (χ : δ → ℤ)
    (hχ : ∀ d, χ d ≤ (finrank K (oldSpace (A := A) (W d)) : ℤ))
    (hc : ∀ d, critical (jetLength (n d)) (k d))
    (q : δ → ι → K × K) (hi : ∀ d, planeDim (n d) (q d) (k d) = 0)
    (hb : ∀ d, planeExact (n d) (q d) (k d+1))
    (ho : ∀ d, testAbove (W d) (p d) (k d) = max (χ d - tri (k d)) 0)
    (ho' : ∀ d, tri (k d) < jetLength (n d) →
      testAbove (W d) (p d) (k d+1) = max (χ d - tri (k d+1)) 0) :
    ∃ x : ι → A →ₐ[K] K, Function.Injective x ∧
      ∀ d, above (W d) (n d) x = max (χ d - jetLength (n d)) 0 := by
  let G := fun d (x : ι → A →ₐ[K] K) => Function.Injective x ∧
    above (W d) (n d) x = max (χ d - jetLength (n d)) 0
  have g : ∀ d, principalOn (chartEval (fun p : A →ₐ[K] K => p)) (G d) := by
    intro d
    let _ := hf d
    exact etale_gluing _ (W d) (p d) (n d) e (affine_separates (K := K))
      (hχ d) (hc d) (q d) (hi d) (hb d) (ho d) (ho' d)
  obtain ⟨x,hx⟩ := affine_common G g
  obtain ⟨j⟩ := ‹Nonempty δ›
  exact ⟨x,(hx j).1,fun d => (hx d).2⟩

end
end BiranII
