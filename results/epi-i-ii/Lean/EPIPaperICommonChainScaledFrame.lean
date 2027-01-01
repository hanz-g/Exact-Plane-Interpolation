import EPIPaperICommonChainShearTests
import EPIPaperICommonChainPointedLift

/-! The split line is the jet direction for both tests over the full open box. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
universe u
variable {R : Type u} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! Allow a constant unit on the high generator, without any change to the pole lattices. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}


def topScale (D : Basis Bool R V) (e : Rˣ) :=
  D.unitsSMul (fun i => if i then e else 1)

theorem topScale_left (D : Basis Bool R V) (e : Rˣ) :
    topScale D e false = D false := by simp [topScale,Basis.unitsSMul_apply]

theorem topScale_right (D : Basis Bool R V) (e : Rˣ) :
    topScale D e true = (e:R) • D true := by simp [topScale,Basis.unitsSMul_apply,Units.smul_def]

def scaleCoeff (e : Rˣ) (a : Fin (n+1) → R) (i : Fin (n+1)) :=
  a i * (e:R)^i.val

theorem write_scale (D : Basis Bool R V) (e : Rˣ) (a : Fin (n+1) → R) :
    write (topScale D e) n a = write D n (scaleCoeff e a) := by
  apply Subtype.ext
  rw [write_val,write_val,topScale_left,topScale_right]
  unfold form
  refine sum_congr rfl (fun i _ => ?_)
  simp only [scaleCoeff,map_mul,map_smul,Algebra.smul_def,mul_pow,map_pow]
  ring

theorem scale_bound (e : Rˣ) (P : ℕ → ℤ) (H : ℤ) :
    atLevel t H P (scaleCoeff e a) ↔ atLevel t H P a :=
  forall_congr' fun i => (e.isUnit.pow i.val).dvd_mul_right

theorem topScale_direction (D : Basis Bool R V) (h : IsUnit (2:R)) (r : R) :
    topScale (moved D r) h.unit true - topScale (moved D r) h.unit false =
      D true + (r-1) • (D false-D true) := by
  rw [topScale_left,topScale_right,h.unit_spec,(moved_eq D r).low,(moved_eq D r).high]
  module
end

section
/-! The scaled frame has exactly the split-line direction on the marked jet and reads every branch unchanged. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame Module
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {K : Type*} [Field K] {f : K[X]} {A B C₀ D₀ : K}
  {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {Q : ℕ → ℤ}

theorem Reads.scaled {U W : ℕ → ℤ} (h : Reads.{u} f A n U W)
    [IsDomain R] (φ : K[X] →+* R) (ht : φ (X-C A) ≠ 0)
    {V : ModuleCat.{u} R} (D : Basis Bool R V) (e : Rˣ) {a b : Fin (n+1) → R}
    (hc : write (topScale (moved D (φ f)) e) n a = write D n b) (H : ℤ) :
    atLevel (φ (X-C A)) H U a ↔ atLevel (φ (X-C A)) H W b := by
  rw [write_scale] at hc
  exact (scale_bound e U H).symm.trans (h φ ht D hc H)

theorem jet_direction {z : K} (hf : (X-C z)^m ∣ 1-f)
    (φ : K[X] →+* R) (ht : φ (X-C z)^m=0) (he : IsUnit (2:R))
    {V : ModuleCat.{u} R} (D : Basis Bool R V) :
    let B := topScale (moved D (φ f)) he.unit
    B true - B false = D true := by
  have hu := map_dvd φ hf
  rw [map_pow,ht,map_sub,map_one,zero_dvd_iff,sub_eq_zero] at hu
  dsimp only
  rw [topScale_direction,← hu,sub_self,zero_smul,add_zero]
end

section
/-! Keep the prescribed line to any chosen precision, uniformly in both tests and all slopes. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide Module
variable {D : Coble.Div} {T : Powers} {z : ℚ} {σ : Equiv.Perm Ten}


variable {p : Problem} {H θ : ℝ} {w : Wide.Window p H}
  {m₀ : Ten → ℤ} {μ : ℤ} {F : Series}

theorem AllSlopes.pointed {K : Type u} [Field K] {z A B C₀ D₀ : K}
    (h : AllSlopes.{u} w θ m₀ μ F)
    (ρ : R →+* K) (hρ : Function.Surjective ρ)
    (v : Points z A B C₀ D₀) (hm : n+4 ≤ m) :
    ∃ q : R[X], q.natDegree ≤ m ∧ (X-C z)^n ∣ 1-q.map ρ ∧
      (∀ t : R, ρ t = 0 → ρ (numerator q m t) = 1) ∧
      ∀ l s : ℚ, 0 < (l:ℝ)-p.lam → (l:ℝ)-p.lam < w.width θ →
        0 < p.σ p.base-s → p.σ p.base-s < w.width θ →
        Realized p m₀ μ F.P F.R l s ∧ Table.{u} (q.map ρ) A B C₀ D₀ p.n F.P F.R := by
  obtain ⟨q,hq,hs,ht,hu⟩ := v.arbitrary_lift hm ρ hρ
  refine ⟨q,hq,ht,hu,fun l s hl hl' hb hb' => ?_⟩
  obtain ⟨_,hy,hf⟩ := h l s hl hl' hb hb'
  exact ⟨hy,hf hs⟩
end

end
end EPI.FastChain
