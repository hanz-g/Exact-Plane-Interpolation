import EPIPaperITopTrace
import EPI.TailLinked

/-! I, Lemma 3.1. One residual section for both tests in the affine
marked-plane model. The hypotheses are two explicit finite-order jet
conditions. The arc and both restriction maps are fixed throughout. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
variable {A B : Div}

def both (v : Ten → K × K) (T : Div) (f s : R K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) :
    Submodule K (sections v T) :=
  U.comap (restrictTo v f T) ⊓ V.comap (restrictTo v s T)

theorem shared (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : symbols D b x y q p a c (q*a-1) = ⊥)
    (S : symbols D b y x p q c a (p*c-1) = ⊥) :
    ∃ L : extending D b →ₗ[K] sections v (D - (a • A + c • B)), Function.Injective L ∧
      ∀ g, g.val = (fibre K x)^a * (fibre K y)^c * (L g).val ∧
        res (fibre K x) (L g).val ∈ topImages D b x y p a c hq ∧
        res (fibre K y) (L g).val ∈ topImages D b y x q c a hp := by
  let T := D - (a • A + c • B)
  let N := (fibre K x)^a * (fibre K y)^c
  have nz : N ≠ 0 := mul_ne_zero (pow_ne_zero _ X.nz) (pow_ne_zero _ Y.nz)
  have ex (g : extending D b) : ∃ r : sections v T, g.val = N * r.val ∧
      res (fibre K x) r.val ∈ topImages D b x y p a c hq ∧
      res (fibre K y) r.val ∈ topImages D b y x q c a hp := by
    obtain ⟨z,e⟩ := (extends_iff _).mp g.property
    obtain ⟨f₁,s₁,r,h⟩ := force X.nz Y.nz cop hq hp ha hc F S z
    have m := central z
    rw [v₀,h] at m
    refine ⟨⟨r,section_cancel d X Y m⟩,e.symm.trans h,
      top_mem hq (truncated_of_lift z _) f₁ h,
      top_mem hp (truncated_of_lift z _) s₁ ?_⟩
    rw [h,mul_comm ((fibre K x)^a)]
  choose l eq ret using ex
  let L : extending D b →ₗ[K] sections v T :=
    { toFun := l
      map_add' := by
        intro u w
        apply Subtype.ext
        apply mul_left_cancel₀ nz
        change N * (l (u+w)).val = N * ((l u).val+(l w).val)
        rw [← eq,mul_add,← eq,← eq]
        rfl
      map_smul' := by
        intro t u
        apply Subtype.ext
        apply mul_left_cancel₀ nz
        change N * (l (t • u)).val = N * (t • (l u).val)
        rw [← eq,mul_smul_comm,← eq]
        rfl }
  refine ⟨L,?_,fun g => ⟨eq g,ret g⟩⟩
  intro g g' m
  apply Subtype.ext
  rw [eq g,eq g']
  exact congrArg (fun u : sections v T => N*u.val) m

theorem lower (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : symbols D b x y q p a c (q*a-1) = ⊥)
    (S : symbols D b y x p q c a (p*c-1) = ⊥) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤
      finrank K (both v (D - (a • A + c • B)) (fibre K x) (fibre K y)
        (topImages D b x y p a c hq) (topImages D b y x q c a hp)) := by
  obtain ⟨L,u,e⟩ := shared d v₀ X Y cop hq hp ha hc F S
  let M := both v (D - (a • A + c • B)) (fibre K x) (fibre K y)
    (topImages D b x y p a c hq) (topImages D b y x q c a hp)
  let t := L.codRestrict M (fun g => (e g).2)
  have ht : Function.Injective t := fun _ _ h => u (congrArg Subtype.val h)
  exact (extending_lower D b).trans (LinearMap.finrank_le_finrank_of_injective ht)

end
end EPI.Incidence.Coble.TwoWeights
