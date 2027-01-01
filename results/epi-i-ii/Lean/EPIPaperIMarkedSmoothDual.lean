import EPI.MarkedSliceResult
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-! Surjectivity on dual numbers detects independence in the cotangent space, with no choice of a Jacobian minor. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

def Reads (ρ : P →+* K) (g : ι → P) (w : P →+* D K) (y : ι → K) :=
  (∀ x, (w x).fst = ρ x) ∧ ∀ i, w (g i) = eps (y i)

def Onto (ρ : P →+* K) (g : ι → P) :=
  ∀ y : ι → K, ∃ w : P →+* D K, Reads ρ g w y

variable {g : ι → P} {ρ : P →+* K} {w : P →+* D K} {y : ι → K}

theorem Reads.square (h : Reads ρ g w y) (x : P) (hx : x ∈ RingHom.ker ρ ^ 2) :
    w x = 0 := by
  change x ∈ RingHom.ker w
  apply (show RingHom.ker ρ ^ 2 ≤ RingHom.ker w from ?_) hx
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  have u : (w a).fst = 0 := (h.1 a).trans ha
  have v : (w b).fst = 0 := (h.1 b).trans hb
  rw [RingHom.mem_ker,map_mul]
  apply TrivSqZeroExt.ext
  · change (w a).fst * (w b).fst = 0
    rw [u,zero_mul]
  change (w a).fst * (w b).snd + (w a).snd * (w b).fst = 0
  rw [u,v,zero_mul,mul_zero,zero_add]

theorem Onto.independent [Fintype ι] (h : Onto ρ g) (c : ι → P)
    (r : ∑ i, c i * g i ∈ RingHom.ker ρ ^ 2) (i : ι) : c i ∈ RingHom.ker ρ := by
  classical
  obtain ⟨w,t⟩ := h (Pi.single i 1)
  have z := congrArg TrivSqZeroExt.snd (t.square _ r)
  rw [map_sum,TrivSqZeroExt.snd_sum,Finset.sum_eq_single i] at z
  · rw [map_mul,t.2 i,Pi.single_eq_same] at z
    change (w (c i)).fst * 1 + (w (c i)).snd * 0 = 0 at z
    rwa [t.1,mul_one,mul_zero,add_zero] at z
  · intro j _ n
    rw [map_mul,t.2 j,Pi.single_eq_of_ne n,show eps (0 : K) = 0 from rfl,mul_zero]
    rfl
  · simp

end
end EPI.Incidence.Coble.MarkedSmooth
