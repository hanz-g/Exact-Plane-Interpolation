import EPI.AdjointSeparate

/-! Distinct parameters separate kernel representatives by successive
multiplication. The argument needs no choice of coordinates at infinity. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {a b l : R K} {s t : K}

variable {ι : Type*} [DecidableEq ι]

theorem isolate (q : Small a) (r : Small b) (z : ι → K) (i : ι) (c : ι → K)
    (S : Finset ι) (j : i ∉ S) (inj : Function.Injective z)
    (V : ι → R K) (p : ∀ x, x ∈ insert i S → Live f g n (V x)) (x : ∀ y, Killed f g n (motion a b (z y)) (V y))
    (j₀ : ∀ y, Killed f g n l (V y))
    (e : ∀ k, n ≤ k → k < n+S.card → ¬ Shared f g a b l k)
    (w : c i • V i + ∑ y ∈ S, c y • V y ∈ pair f g n) :
    c i = 0 := by
  induction S using Finset.induction_on generalizing n V with
  | empty =>
    simp only [Finset.sum_empty,add_zero] at w
    by_contra t
    exact (p i (Finset.mem_insert_self ..)).2 (((pair f g n).smul_mem_iff t).mp w)
  | @insert l S h ih =>
    rw [Finset.mem_insert,not_or] at j
    rw [Finset.card_insert_of_notMem h] at e
    rw [Finset.sum_insert h] at w
    let L := motion a b (z l)
    have gL : Small L := small_motion q r _
    have p' (y) (a : y ∈ insert i S) : Live f g (n+1) (L * V y) :=
      separate (p y (by rw [Finset.mem_insert] at a ⊢;exact a.imp_right (fun k => Finset.mem_insert_of_mem k))) (x y) (j₀ y)
        (fun h' => by rw [inj h',Finset.mem_insert] at a; exact a.elim (Ne.symm j.1) h) q r (e n le_rfl (by omega))
    have y := act f g gL w
    rw [mul_add,mul_add,Finset.mul_sum,mul_smul_comm,mul_smul_comm] at y
    have k : c l • (L * V l) ∈ pair f g (n+1) :=
      Submodule.smul_mem _ _ (x l)
    have t := Submodule.sub_mem _ y k
    rw [show c i • (L*V i)+(c l • (L*V l)+∑ z ∈ S,L*(c z • V z))-c l • (L*V l) =
      c i • (L*V i)+∑ z ∈ S,c z • (L*V z) by simp only [mul_smul_comm];abel] at t
    exact ih j.2 (fun y => L*V y) p'
      (fun y => transport f g gL (x y)) (fun y => transport f g gL (j₀ y)) (fun k s t => e k (by omega) (by omega)) t

end
end EPI.Adjoint
