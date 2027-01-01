import EPIMixedAdjointVanishing
import EPI.CobleFixed

/-! A small adjoint obstruction including the indivisible isotropic boundary. -/

namespace EPI.Mixed.Moving
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.PolynomialJet EPIOneMarkedRees EPI.Leading BiranII
open EPI.Incidence.Coble renaming norm → sqD
variable {K : Type*} [Field K] {v : Ten → K × K} {D A B C X Y : Div}

section
/-! The strict quarter inequality at the square-zero adjoint of canonical degree two. -/
open EPI.Adjoint EPI.Quartet.Criteria EPIShared.ActualAtSitesMatrix

/-- If the elementary self-intersection bound was insufficient, the
adjoint is future. The one new isotropic case has canonical degree two. -/
theorem adjoint_size (q : (Kdot D)^2 < sqD D) :
    0 ≤ sqD (D-canonical) ∧
    (sqD (D-canonical) = 0 → Kdot (D-canonical) = 2 ∧ sqD (projection D)=4) := by
  have e := even_square (orthogonal D)
  rw [projected_square] at e
  have p : (Kdot D)^2+2 ≤ sqD D := by omega
  rw [norm_sub,← Kdot,k_sub,show Kdot canonical = -1 from canonical_square,
    show sqD canonical = -1 from canonical_square,projected_square]
  refine ⟨by linarith only [p,sq_nonneg (Kdot D-1)],?_⟩
  intro h
  have w : Kdot D = 1 := by
    have m : (Kdot D-1)^2 ≤ 0 := by linarith only [p,h]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm m (sq_nonneg _)))
  rw [w] at h ⊢
  constructor <;> linarith

theorem not_twice (q : (Kdot D)^2 < sqD D) (h : sqD (D-canonical)=0) (A : Div) :
    D-canonical ≠ A+A := by
  intro em
  have k : projection (D-canonical)=projection D := by
    unfold EPI.Incidence.Coble.projection
    simp only [k_sub,show Kdot canonical = -1 from canonical_square,
      sub_neg_eq_add,add_smul,one_smul]
    abel
  rw [em,project_add] at k
  have p := (adjoint_size q).2 h
  have j := p.2
  rw [← k,norm_add,← EPI.Incidence.Coble.norm] at j
  have := even_square (orthogonal A)
  omega

/-- Strict quarter bound even on the isotropic boundary. Equality would
force every weight, and then the adjoint itself, to be even. -/
theorem strict_quarter (h : Nonnegative D) (q : (Kdot D)^2 < sqD D)
    {e : Ten → ℕ} {L : ℕ} (u : L+normSq e ≤ product (above (ordersOf D)) e) :
    4*L < (D.1.toNat+3)^2 := by
  obtain ⟨d,m⟩ := adjoint_degree h
  let A := D-canonical
  have w : (L:ℤ) + (∑ j, (e j:ℤ)^2) ≤ ∑ j, A.2 j * (e j:ℤ) := by
    unfold A
    simp only [m]
    unfold normSq product at u
    exact_mod_cast u
  have l : (∑ j, (A.2 j-2*(e j:ℤ))^2) =
      (∑ j,A.2 j^2) + 4*(∑ j,(e j:ℤ)^2) - 4*(∑ j, A.2 j * (e j:ℤ)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have r : 0 ≤ ∑ j, (A.2 j-2*(e j:ℤ))^2 := sum_nonneg fun _ _ => sq_nonneg _
  have f : 0 ≤ sqD A := (adjoint_size q).1
  by_contra! g
  have y : A.1^2 ≤ 4*(L:ℤ) := by
    unfold A
    rw [d]
    exact_mod_cast g
  have t := norm_formula A
  have x : sqD A=0 := by omega
  have z : ∑ j, (A.2 j-2*(e j:ℤ))^2 = 0 := by omega
  have p := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A.2 j-2*(e j:ℤ)))).mp z
  have a : A.1^2 = 4*(L:ℤ) := by omega
  have ev : A.1%2=0 := by have := square_mod_four A.1;omega
  apply not_twice q x (A.1/2,fun j => (e j:ℤ))
  change A = _
  refine Prod.ext (show A.1=A.1/2+A.1/2 by omega) (funext fun j => ?_)
  have w' := sub_eq_zero.mp (sq_eq_zero_iff.mp (p j (mem_univ _)))
  change A.2 j=(e j:ℤ)+e j
  omega
end

section
/-! The effective obstruction when the section count exceeds the projected bound. -/
open EPI.Adjoint EPI.Quartet.Criteria EPIShared.ActualAtSitesMatrix

theorem plane_surplus (h : Nonnegative D)
    (bad : sqD (projection D)+4 < 2*(h0 v D:ℤ)) :
    tri (D.1.toNat+1) < finrank K (EPI.Incidence.Coble.sections v D)+jetLength (ordersOf D) := by
  have w := cost_exact D h.2
  have m := cast_tri (D.1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg h.1] at m
  have u : (-1:ℤ) ≤ (Kdot D)^2+Kdot D := by nlinarith [sq_nonneg (2*Kdot D+1)]
  rw [projected_square,h0_eq h.1,norm_formula] at bad
  have z : (D.1+1)*(D.1+1+1) = D.1^2+3*D.1+2 := by ring
  have := k_formula D
  omega

/-- The co-length computation produces a small effective class even at
the non-divisible isotropic boundary. -/
theorem raw_obstruction [Infinite K] (hp : Function.Injective v) (good : Nonnegative D)
    (q : (Kdot D)^2 < sqD D) (bad : sqD (projection D)+4 < 2*(h0 v D:ℤ)) :
    ∃ R, Effective v R ∧ 0 < R.1 ∧ 2*R.1 < (D-canonical).1 ∧
      EPI.Incidence.Coble.pair (D-canonical) R ≤ sqD R := by
  let p := v
  let d := D.1.toNat
  let w := ordersOf D
  let I := powers p w
  have h : ∀ i, AtPoint (p i) (I i) := fun i => ⟨w i,le_rfl⟩
  let _ : ∀ i, Module.Finite K (R K ⧸ I i) := fun i => (h i).finite
  let _ := finite_all p I hp h
  have strict : finrank K (piece (⨅ i, I i) (d+1)) < colength (⨅ i, I i) := by
    have t := piece_dim (⨅ i, I i) (d+1)
    have r := plane_surplus good bad
    rw [length_inf I (separate_ideals p I hp h)]
    have l : (∑ i, colength (I i)) = jetLength w := by
      simp only [I,EPI.Adjoint.powers,colength,quotient_length,jetLength]
    rw [l]
    change finrank K _ + finrank K (EPI.Adjoint.sections (⨅ i, powers p w i) (d+1)) = _ at t
    rw [plain_sections] at t
    change tri (d+1) < finrank K (system w p d)+jetLength w at r
    omega
  obtain ⟨φ,y,z,s⟩ := obstruction _ strict
  let _ : Module.Finite K (AlgebraOf φ) := cofinite s
  obtain ⟨u,g,r⟩ := has_curve (⨅ i, I i)
  obtain ⟨f,m⟩ := minimal_exists φ ⟨u,s g,r⟩
  choose e _ mem _ l using fun i => capped_local_power (p i) (w i) m.2.1
  have ub : colength (radical φ) + normSq e ≤ product (above w) e :=
    EPI.Adjoint.upper p I hp φ s m.1 (fun i => (w i+1)*e i) (fun i => (e i)^2) l
  have t := strict_quarter good q ub
  obtain ⟨a,b,c⟩ := EPI.Adjoint.bounds φ y z m t
  have j : 2*f.totalDegree < d+3 := by
    by_contra! o
    rw [show D.1.toNat+3-f.totalDegree = f.totalDegree by unfold d at o;omega] at c
    unfold d at o
    nlinarith only [o,b,c,t]
  let Y : Div := (f.totalDegree,fun i => e i)
  have eff : Effective v Y := by
    exact ⟨Int.natCast_nonneg _,f,mem_sections.mpr ⟨by simp [Y],
      by simpa only [Y,ordersOf,Int.toNat_natCast] using mem⟩,m.2.1⟩
  obtain ⟨d',w'⟩ := adjoint_degree good
  refine ⟨Y,eff,by change 0 < (f.totalDegree:ℤ); exact_mod_cast (show 0 < f.totalDegree from a),?_,?_⟩
  · rw [d']
    change (2:ℤ) * f.totalDegree < (d:ℤ)+3
    exact_mod_cast j
  have b' : f.totalDegree*(d+3-f.totalDegree)+normSq e ≤ product (above w) e :=
    (Nat.add_le_add_right c _).trans ub
  have k := Int.ofNat_le.mpr b'
  unfold EPI.Incidence.Coble.pair EPI.Incidence.Coble.norm
  simp only [EPI.Incidence.Coble.pair,d',w',Y]
  unfold normSq product at k
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_add,Nat.cast_ofNat] at k
  push_cast at k
  change _ ≤ ∑ i, (above (ordersOf D) i:ℤ) * (e i:ℤ) at k
  unfold d at k
  simp only [sq] at k
  linarith only [k]
end

section
/-! A future residual and a strictly negative intersection, including the null boundary. -/
theorem cone_proj (h : Future A) : Future (projection A) := by
  have t : Future (projection plane) := ⟨by decide,by decide +kernel⟩
  have y := h.pairing t
  have b : pair A (projection plane) = (projection A).1 := by
    rw [projection_degree,show projection plane = plane+(-3:ℤ) • canonical from rfl,
      add_pair,scale_pair,← Kdot,commute A,plane_pair]
    ring
  rw [b] at y
  refine ⟨y.lt_of_ne fun z => ?_,by rw [projected_square]; exact add_nonneg h.2 (sq_nonneg _)⟩
  have e := degree_zero z.symm (show 0 ≤ sqD (projection A) by
    rw [projected_square];exact add_nonneg h.2 (sq_nonneg _))
  have m := projected_square A
  rw [e,show sqD 0=0 by simp [EPI.Incidence.Coble.norm,pair]] at m
  have k : Kdot A = 0 := sq_eq_zero_iff.mp (le_antisymm (by have := h.2;omega) (sq_nonneg _))
  rw [projection_degree,k] at z
  have := h.1
  omega

theorem double_residual (r : 0 ≤ sqD A) (l : 2*B.1 < A.1)
    (q : pair A B ≤ sqD B) : Future (A-(B+B)) := by
  constructor
  · rw [Prod.fst_sub,Prod.fst_add];omega
  rw [norm_sub,norm_add,add_pair,← EPI.Incidence.Coble.norm]
  omega

theorem negative_intersection (r : 0 ≤ sqD A) (n : sqD A=0 → Kdot A=2)
    (p : 0 < B.1) (l : 2*B.1 < A.1) (q : pair A B ≤ sqD B) :
    pair A B < 0 := by
  by_contra! w
  have x : Future A := ⟨by omega,r⟩
  have y : Future B := ⟨p,w.trans q⟩
  have g := (double_residual r l q).pairing y
  rw [sub_eq_add_neg,pair_add,pair_neg,pair_add] at g
  change 0 ≤ pair A B + -(sqD B+sqD B) at g
  have z : pair A B=0 := by omega
  have c := x.proportional y z
  have j := congrArg (fun X => pair A X) c
  change pair _ _ = pair _ _ at j
  rw [scale_pair,scale_pair,z,mul_zero,← EPI.Incidence.Coble.norm] at j
  have a := n ((mul_eq_zero.mp j.symm).resolve_left p.ne')
  have f := congrArg Kdot c
  unfold Kdot at f
  rw [pair_scale,pair_scale,← Kdot,← Kdot,a] at f
  have b : 0 < Kdot B := pos_of_mul_pos_right (by rw [f];omega) x.1.le
  linarith only [f,l,mul_le_mul_of_nonneg_left (show 1 ≤ Kdot B by omega) x.1.le]
end

end
end EPI.Mixed.Moving
