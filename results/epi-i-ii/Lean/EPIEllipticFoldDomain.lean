import EPIEllipticLatticeTranslations

/-! Reduce a grouped frequency by two Euclidean divisions and at most one half turn. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

theorem Orbit.parity (g : Orbit n h v d u e) (p : 2*N = n+h)
    (a : Even (v+N-d)) : Even (u+N-e) := by
  obtain ⟨w,z⟩ := a
  obtain ⟨s,t,rfl,i|i⟩ := g.translated
  · refine ⟨w + (s+t)*N - s*n,?_⟩
    linear_combination z - i - (s+t)*p
  · refine ⟨w + (s+t)*N - s*n - e,?_⟩
    linear_combination z - i - (s+t)*p

theorem Fold.reduce (m : 0 < n) (e : ℕ) : ∃ d : ℕ, d ≤ n ∧ Fold n d e := by
  let a : ℤ := e % (2*(n:ℤ))
  let t : ℤ := e / (2*(n:ℤ))
  have p : (0:ℤ) < 2*n := by omega
  have h : (e:ℤ) = a+2*n*t := (Int.emod_add_mul_ediv _ _).symm
  have q : 0 ≤ a := Int.emod_nonneg _ p.ne'
  have r : a < 2*n := Int.emod_lt_of_pos _ p
  by_cases b : a ≤ n
  · exact ⟨a.toNat,by omega,Or.inl ⟨t,by omega⟩⟩
  refine ⟨(2*(n:ℤ)-a).toNat,by omega,Or.inr ⟨t+1,?_⟩⟩
  rw [Int.toNat_of_nonneg (by omega)]
  linarith

theorem Shift.reduce (p : 0 < h) (u a : ℤ) :
    ∃ v : ℤ, -a < v ∧ v ≤ 2*h-a ∧ Shift h v u := by
  let t := (u+a-1)/(2*h)
  let x := (u+a-1)%(2*h)
  have r : 0 < 2*h := by omega
  have w : 0 ≤ x := Int.emod_nonneg _ r.ne'
  have i : x < 2*h := Int.emod_lt_of_pos _ r
  have y : x+2*h*t = u+a-1 := Int.emod_add_mul_ediv _ _
  exact ⟨x+1-a,by omega,by omega,t,by omega⟩

theorem representative (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (a : Even (u+N-e)) :
    ∃ v d, Fundamental n N l v d ∧ Orbit n h v d u e := by
  obtain ⟨d,w,f⟩ := Fold.reduce m e
  obtain ⟨v,q,r,s⟩ := Shift.reduce b.height u (l d)
  have y : Orbit n h v d u e := Or.inl ⟨s,f⟩
  have j := y.symm.parity p a
  rcases le_or_gt v (l d) with t|t
  · exact ⟨v,d,⟨w,j,q,t⟩,y⟩
  have x := Orbit.next h v w
  have c := b.comp d w
  exact ⟨v-h,n-d,⟨by omega,x.parity p j,by omega,by omega⟩,x.symm.trans y⟩

end
end EPI.Elliptic
