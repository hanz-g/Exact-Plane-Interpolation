import EPI.TorsionMatrix

/-! A full-column system reflects spans and coefficients from generic to special. A left inverse at the special point reduces the assertion to the square case. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open Matrix
variable {p : Place S K L} {ι τ : Type*} [Fintype ι]

variable {A : Matrix τ ι K} {B : Matrix τ ι L}

theorem Entries.applyVec (h : Entries p A B) {u : ι → K} {v : ι → L}
    (l : ∀ i, Related p (u i) (v i)) (j : τ) :
    Related p (A.mulVec u j) (B.mulVec v j) :=
  Related.sum univ (fun i _ => (h j i).mul (l i))

variable [Fintype τ]

omit [Fintype ι] in
theorem Entries.compose {C : Matrix ι τ K} {D : Matrix ι τ L}
    (h : Entries p C D) (t : Entries p A B) : Entries p (C*A) (D*B) :=
  fun i j => Related.sum univ (fun k _ => (h i k).mul (t k j))

theorem Entries.minor [DecidableEq ι] (h : Entries p A B) (t : Function.Injective A.mulVec) :
    ∃ (C : Matrix ι τ K) (D : Matrix ι τ L), Entries p C D ∧ (C*A).det ≠ 0 := by
  classical
  have _ := h
  obtain ⟨l,e⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr t)
  let C := LinearMap.toMatrix' l
  choose D y using fun i j => lift_value p (C i j)
  refine ⟨C,Matrix.of D,y,?_⟩
  have a (u : ι → K) : (C*A).mulVec u = u := by
    rw [← mulVec_mulVec,show C = LinearMap.toMatrix' l by rfl,LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun e u
  have i : Function.Injective (C*A).mulVec := fun u v b => by rwa [a,a] at b
  exact isUnit_iff_ne_zero.mp ((C*A).isUnit_iff_isUnit_det.mp
    (mulVec_injective_iff_isUnit.mp i))

theorem Entries.injective (h : Entries p A B) (t : Function.Injective A.mulVec) :
    Function.Injective B.mulVec := by
  classical
  obtain ⟨C,D,w,n⟩ := h.minor t
  intro u v e
  apply (w.compose h).inj n
  rw [← mulVec_mulVec,← mulVec_mulVec,e]

theorem Entries.coordinates (h : Entries p A B) (t : Function.Injective A.mulVec)
    {x : τ → K} {y : τ → L} (l : ∀ i, Related p (x i) (y i))
    (v : ι → L) (e : B.mulVec v = y) :
    ∃ u, A.mulVec u = x ∧ ∀ i, Related p (u i) (v i) := by
  classical
  obtain ⟨C,D,w,n⟩ := h.minor t
  obtain ⟨z,k,q⟩ := (w.compose h).solve n (w.applyVec l)
  have r : v = z := (w.compose h).inj n (by rw [k,← mulVec_mulVec,e])
  subst z
  exact ⟨_,funext fun i => (h.applyVec q i).unique (by rw [e];exact l i),q⟩

end
end EPI.Incidence.Coble.Torsion
