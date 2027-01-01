import EPIPaperIOldFaces

/-! One affine chart and its point at infinity for each exceptional line. The projective equivalence is equality of all minors. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

def side : Option K → Fin 2
  | none => 0
  | some _ => 1

def dirCoord : Option K → Fin 2 → K
  | none => 0
  | some x => ![0,x]

def dirRay (a : Option K) := PlaneBlowup.ray (side a) (dirCoord a 1)

theorem dir_zero (a : Option K) : dirCoord a 0 = 0 := by cases a <;> rfl

theorem dir_eq {a b : Option K} : Parallel (dirRay a) (dirRay b) ↔ a = b := by
  refine ⟨fun l => ?_,fun t => t ▸ refl_line _⟩
  have h := l 0 1
  cases a <;> cases b <;> simp [dirRay,side,dirCoord,PlaneBlowup.ray] at h ⊢
  exact h

theorem dir_normal (u : Fin 2 → K) :
    ∃ a : Option K, Parallel (dirRay a) u := by
  by_cases h : u 1 = 0
  · refine ⟨none,Parallel.symm (Parallel.of_scale (c:=u 0) ?_)⟩
    funext i
    fin_cases i <;> simp [dirRay,side,dirCoord,PlaneBlowup.ray,h]
  refine ⟨some (u 0 / u 1),Parallel.symm (Parallel.of_scale (c:=u 1) ?_)⟩
  funext i
  fin_cases i <;> simp [dirRay,side,dirCoord,PlaneBlowup.ray,mul_div_cancel₀ _ h]

theorem normalized_ray {u : Fin 2 → K} (n : u ≠ 0) :
    ∃! a : Option K, Parallel (dirRay a) u := by
  obtain ⟨a,p⟩ := dir_normal u
  exact ⟨a,p,fun b q => dir_eq.mp (q.trans n p.symm)⟩

end
end EPI.Incidence.Coble.SpecialNode
