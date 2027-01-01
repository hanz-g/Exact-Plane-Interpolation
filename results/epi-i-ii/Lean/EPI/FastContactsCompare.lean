import EPI.FastContactsRuling

/-! The same quotient frame on an ordinary plane ruling and on either branch of an old double point. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {n : ℕ} {D : Levels → H n K} {P : Fin n → K}

theorem compare_ruling [CharZero K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : FastSmooth.Comparison D P R₀ ν k₀ k₁ t)
    (a : eval ν (axis K) ≠ 0) (b : k₁ ≠ 0) (c : t ≠ 0) :
    ∃ M, Ruling (point e) ν (fiberAt P D) M := by
  have f (v w : K) := l.value v w
  simp only [split_change e s,pair_change] at f
  have nz : k₀ ≠ 0 := by
    intro h
    have r := f 0 1
    rw [h,zero_mul,mul_zero,mul_zero,mul_one,add_zero] at r
    exact mul_ne_zero b (split_right e (mul_ne_zero a c)) r.symm
  refine ⟨⟨eval ν (axis K),0,eval ν (conic K),eval ν (axis K)*t,
    by rw [zero_mul,sub_zero];exact mul_ne_zero a (mul_ne_zero a c)⟩,rfl,rfl,
    k₀,k₁,nz,b,fun v w => ?_⟩
  simp only [Frame.left,Frame.right,zero_mul,add_zero,f,mul_assoc,add_comm (eval ν (conic K)*v)]

theorem old_ruling [CharZero K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (p : Represents (oldVector e r b₀) i z) :
    ∃ M, Ruling (point e) (Cusp.spot (point e) (r,b₀))
      (fiberAt z (oldLayer (site (point e) (indexOf r)) i W)) M := by
  obtain ⟨a,t,n,u⟩ := p
  obtain ⟨Q,k,v⟩ := finite_simple (opens e) r b₀
  have f := chart_at e (r,b₀)
  have l := axis_spot (opens e) (r,b₀)
  have c := old_comparison e s (indexOf r) (index_ne r) (r,b₀) n (divides e r b₀) k u a f
  exact compare_ruling e s c l (mul_ne_zero l n) (div_ne_zero (pow_ne_zero _ v)
    (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ n)))

theorem ordinary_ruling [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : Equation (point e) F)
    {Q : Fin 3 → K} (h : ¬ OnMark (point e) Q) (p : Q ≠ 0) (a : eval Q F = 0) :
    ∃ ν M, ν ≠ 0 ∧ Parallel Q (Image.atPair (point e) ν) ∧
      Ruling (point e) ν (fiberAt Q (sheets W)) M := by
  obtain ⟨v,b,q⟩ := l.surjective (opens e) (point_solves e) a
  obtain ⟨i,j⟩ := ordinary_param e h q b
  obtain ⟨t,g⟩ := q.scale (atPair_ne (opens e) (point_solves e) b)
  have n : t ≠ 0 := fun r => p (by rw [g,r,zero_smul])
  obtain ⟨M,k⟩ := compare_ruling e s (compare_sheets s g) i (mul_ne_zero n i)
    (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ j))
  exact ⟨v,M,b,q,k⟩

theorem last_fiber (W : Levels → Bin K) (z : Fin 2 → K) :
    fiberAt z (lastLayers W) = fiberAt (present z) (sheets W) := by
  simp only [fiberAt,lastLayers,Function.comp_apply,last_eval,present]

theorem line_ruling [CharZero K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (k : Fin 4) :
    ∃ M, Ruling (point e) ![root (point e) k,1] (fiberAt (lineSpot (point e) k) (lastLayers W)) M := by
  rw [last_fiber]
  have h := residual_away (opens e) (point_solves e) k
  have w : Parallel (residualPoint (point e) k) (Image.atPair (point e) ![root (point e) k,1]) :=
    fun _ _ => mul_comm ..
  obtain ⟨a,b⟩ := ordinary_param e h w
    (fun r => one_ne_zero (congrFun r 1 : (1:K) = 0))
  have n : (boundary (point e) k 1)⁻¹ ≠ 0 := inv_ne_zero ((opens e).line k)
  exact compare_ruling e s (compare_sheets s (presents (opens e) (point_solves e) k)) a
    (mul_ne_zero n a) (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ b))

end
end EPI.Incidence.Coble.FastContacts
