import EPI.TorsionSquare

/-! Lift the special kernel pair while forcing its residual into the single prescribed obstruction direction. The resulting pair still reduces to the prescribed one. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {T B : Type*} [CommRing T] [Algebra K T]
    [CommRing B] [Algebra L B]

variable {R : RingLink p T B} {U V : ℕ → Submodule K T} {A C : ℕ → Submodule L B}
    {x g y : T} {u v w : B} {d n : ℕ}

def Expansion (R : RingLink p T B) (A : ℕ → Submodule L B) (u : B) (d : ℕ) (w z : B) :=
  ∃ r ∈ A d, ∃ s ∈ A d, ∃ c : L, (∃ P, R.rel P r) ∧ (∃ Q, R.rel Q s) ∧
    u^d*r-s+c • w = z

theorem zero_combination {ι : Type} [Fintype ι] (R : RingLink p T B)
    {r : ι → B} {l : ι → L} (t : ∀ i, ∃ a, R.rel a (r i)) (z : ∀ i, Related p 0 (l i)) :
    R.rel 0 (∑ i, l i • r i) := by
  choose a h using t
  have y := R.toLink.sum univ (fun i _ => R.smul (z i) (h i))
  simpa only [zero_smul,sum_const_zero] using y

theorem gather {ι : Type} [Fintype ι] {z : ι → B} {l : ι → L}
    (h : ∀ i, Expansion R A u d w (z i)) (t : ∀ i, Related p 0 (l i)) :
    ∃ r ∈ A d, ∃ s ∈ A d, ∃ c : L, R.rel 0 r ∧ R.rel 0 s ∧
      u^d*r-s+c • w = ∑ i, l i • z i := by
  choose r a s b c j k e using h
  refine ⟨_,(A d).sum_mem (fun i _ => (A d).smul_mem (l i) (a i)),
    _,(A d).sum_mem (fun i _ => (A d).smul_mem (l i) (b i)),∑ i, l i*c i,
    zero_combination R j t,zero_combination R k t,?_⟩
  rw [mul_sum,← sum_sub_distrib,Finset.sum_smul,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← e,smul_add,smul_sub,mul_smul,mul_smul_comm]

theorem Compatible.normalize [Module.Finite K (U d)] [Module.Finite K (U (d+d))]
    [Module.Finite L (A (d+d))] (q : Compatible R U A x u d) (s : Simple U x d g)
    (l : Remains U x d g) (e : g ≠ 0) (i : y ∈ U (d+d)) (o : ¬ Hit U x d y)
    (m : w ∈ A (d+d)) (a : R.rel y w) :
    ∃ r ∈ A d, ∃ z ∈ A d, ∃ c : L, R.rel g r ∧ R.rel (x^d*g) z ∧ u^d*r-z = c • w := by
  have lifts (b : T) (h : b ∈ U (d+d)) :
      ∃ v ∈ A (d+d), R.rel b v ∧ Expansion R A u d w v := by
    obtain ⟨r,t,j,k,c,rfl⟩ := complete q.left q.square s l e i o b h
    obtain ⟨P,f,bP⟩ := q.lift _ t
    obtain ⟨Q,n,bQ⟩ := q.lift _ k
    obtain ⟨C,bC⟩ := lift_value p c
    exact ⟨_,(A _).add_mem (q.error_mem f n) ((A _).smul_mem C m),
      R.add (R.sub (R.mul (R.pow q.coordinate d) bP) bQ) (R.smul bC a),
      P,f,Q,n,C,⟨_,bP⟩,⟨_,bQ⟩,rfl⟩
  obtain ⟨r,t,P⟩ := q.lift _ l.1
  obtain ⟨b,f,Q⟩ := q.lift _ l.2
  have E : R.rel 0 (u^d*r-b) := by simpa using R.sub (R.mul (R.pow q.coordinate d) P) Q
  obtain ⟨z,c,j,k,bz⟩ := Link.Reflects.correction q.reflect₂ q.target.le lifts (q.error_mem t f) E
  obtain ⟨r',h,b',n,C,D,F,Y⟩ := gather j k
  rw [bz] at Y
  refine ⟨r-r',(A _).sub_mem t h,b-b',(A _).sub_mem f n,C,
    by simpa using R.sub P D,by simpa using R.sub Q F,?_⟩
  rw [mul_sub]
  linear_combination -Y

end
end EPI.Incidence.Coble.Torsion
