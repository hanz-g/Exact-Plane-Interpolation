import EPI.TorsionTest

/-! On a square test of corank one every obstruction vector completes the image to the entire target. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
    {U V : ℕ → Submodule K T} {x g y : T} {d n : ℕ}

def Bounded (U : ℕ → Submodule K T) (x : T) (d : ℕ) := image U x d ≤ U (d+d)
def Square (U : ℕ → Submodule K T) (d : ℕ) := finrank K (U (d+d)) = 2*finrank K (U d)

theorem Strict.bounded (h : Strict U x) (d : ℕ) : Bounded U x d := by
  intro y e
  obtain ⟨r,a,s,b,rfl⟩ := mem_image.mp e
  exact (U _).sub_mem (h.power d a) (h.mono (Nat.le_add_right _ _) b)

theorem outside [Module.Finite K (U d)] [Module.Finite K (U (d+d))]
    (t : Square U d) (z : Defect U x d) : ∃ y ∈ U (d+d), ¬ Hit U x d y := by
  by_contra! g
  have l : U (d+d) ≤ image U x d := fun v e => mem_image.mpr (g v e)
  have j := Submodule.finrank_mono l
  rw [t] at j
  exact z.low.not_ge j

theorem zero_simple [Module.Finite K (U d)] (s : Simple U x d 0) :
    finrank K (image U x d) = 2 * finrank K (U d) := by
  have h : LinearMap.ker (test U x d) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v e
    have w := mem_kernel.mp (LinearMap.mem_ker.mpr e)
    obtain ⟨c,z⟩ := s (r:=v.1.val) ⟨v.1.property,w.symm ▸ v.2.property⟩
    rw [smul_zero] at z
    exact Prod.ext (Subtype.ext z) (Subtype.ext (by rw [← w,z,mul_zero];rfl))
  have t := image_rank (x:=x) (U:=U) (d:=d)
  rwa [h,finrank_bot,add_zero] at t

theorem complete [Module.Finite K (U d)] [Module.Finite K (U (d+d))]
    (b : Bounded U x d) (q : Square U d) (s : Simple U x d g) (l : Remains U x d g)
    (e : g ≠ 0) (m : y ∈ U (d+d)) (o : ¬ Hit U x d y) :
    ∀ v ∈ U (d+d), ∃ r ∈ U d, ∃ a ∈ U d, ∃ t : K, x^d*r-a+t • y = v := by
  have h : image U x d < image U x d ⊔ K ∙ y := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro t
    apply o
    rw [← mem_image]
    have k := le_trans (show K ∙ y ≤ image U x d ⊔ K ∙ y from le_sup_right) t
    rwa [Submodule.span_singleton_le_iff_mem] at k
  have t : image U x d ⊔ K ∙ y = U (d+d) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le b ?_) ?_
    · rwa [Submodule.span_singleton_le_iff_mem]
    rw [q,← s.rank l e]
    exact Submodule.finrank_lt_finrank_of_lt h
  intro v z
  rw [← t,Submodule.mem_sup] at z
  obtain ⟨a,j,k,w,rfl⟩ := z
  obtain ⟨r,i,a,l,rfl⟩ := mem_image.mp j
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  exact ⟨r,i,a,l,c,rfl⟩

end
end EPI.Incidence.Coble.Torsion
