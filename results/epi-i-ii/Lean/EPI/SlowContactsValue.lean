import EPI.SlowContactsTangent

/-! The coefficient at the second pole of each degree-one ruling is the polar term of the displaced node. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

open FastCurve
variable {s : Bin (Geometric K)} {b₀ b₁ : Bool} {i' : Fin 2}

variable {old moved : Ten → L × L} {j' q' s' : Bin L} {c h : L} {Z : Fin 2 → L}

variable {O : Ten → Geometric K × Geometric K} {U : Fin 2 → Geometric K}
variable {J' Q' : Bin (Geometric K)} {c' : Geometric K}

def constantPoint (z : Fin 2 → K) := genericMap K ∘ (PowerSeries.C ∘ z)

theorem constant_at (z : Fin 2 → K) : At (standard K) z (constantPoint z) :=
  fun j => ⟨PowerSeries.C (z j),PowerSeries.constantCoeff_C _,rfl⟩

theorem ray_at (z : Fin 2 → K) (i : Fin 2) :
    At (standard K) (ray i (z 1)) (ray i (constantPoint z 1)) := by
  intro j
  by_cases h : j = i
  · simp only [PlaneBlowup.ray,h,↓reduceIte]
    exact Related.one _
  simp only [PlaneBlowup.ray,h,↓reduceIte]
  exact constant_at z 1

theorem Matches.value (r : Matches S (X 0) s L₀) (h : z 0 = 0) :
    eval (constantPoint z) s = eval (constantPoint z)
      (MvPolynomial.map (genericMap K) (L₀.layer 1)) * genericMap K PowerSeries.X := by
  have d : binaryLayer (L₀.layer 0) (L₀.layer 1) = L₀.layer := by
    funext j
    fin_cases j <;> rfl
  have k := two_terms L₀.base (L₀.layer 0) (L₀.layer 1)
  rw [d,r.fixed] at k
  rw [← r.member,k,map_X,map_add,map_mul,map_X,map_mul,map_C,
    map_add,map_mul,eval_X,map_mul,eval_C]
  simp [constantPoint,h]

theorem pole (p : ValuedArc.Pencil (standard K) e F O v J' Q' c')
    (r : At (standard K) u U) (m : v 0 = move (genericMap K PowerSeries.X) U)
    (o : O 0 = (0,0)) (l : Related (standard K) 0 (genericMap K PowerSeries.X))
    (a : Matches S (X 0) (firstCurve v (J'+c' • (Q'*Q')) i) L₀) (b : z 0 = 0) :
    eval z (MvPolynomial.map PowerSeries.constantCoeff (L₀.layer 1)) =
      eval (ray i (z 1)) (top 1 (direction u (affine F))) := by
  have n := step_ne (generic_inj K)
  obtain ⟨g,t,k⟩ := leading_line p r m o l n
  have d := a.value b
  have h : constantPoint z 0 = 0 := by simp [constantPoint,b]
  have y : J'+c' • (Q'*Q') ∈ markedIdeal (v 0) ^ 1 := (mem_sections.mp p.member).2 0
  rw [firstCurve,exceptional_value i y h,k,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,mul_comm] at d
  have w := (of_coeff t).val (ray_at z i)
  rw [mul_right_cancel₀ n d] at w
  exact ((Linked.fixed (standard K) (L₀.layer 1)).val (constant_at z)).unique w

end
end EPI.Incidence.Coble.SlowContacts
