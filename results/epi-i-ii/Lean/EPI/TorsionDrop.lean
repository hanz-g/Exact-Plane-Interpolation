import EPI.TorsionLevels

/-! Strict degree lowering on a restricted system A+B when the residual jet map for B is onto. The correction preserves every assigned order at the marked points. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

open EPIShared.ActualAtSitesMatrix

theorem Direction.drop (h : Direction f w) (s : Actual v a f) (l : 0 ≤ b.1)
    (t : Full v b) {x : Coord f} (p : x ∈ layer v f (a+b) (d+1))
    (q : res f (vanishAt w)*x ∈ layer v f (a+b) (d+1)) :
    x ∈ layer v f (a+b) d := by
  obtain ⟨P,u,rfl⟩ := mem_W.mp p
  obtain ⟨Q,r,e⟩ := mem_W.mp q
  have o : f ∣ vanishAt w*P-Q := res_zero.mp (by rw [map_sub,map_mul,e,sub_self])
  obtain ⟨H,m⟩ := o
  let n := b.1.toNat + d
  have z : (twist (a+b) (d+1)).1.toNat = f.totalDegree+(n+1) := by
    simp only [twist,Prod.fst_add,Nat.cast_add,Nat.cast_one]
    have := s.degree
    unfold n
    omega
  have c := (mem_sections.mp u).1
  have j := (mem_sections.mp r).1
  rw [z] at c j
  obtain ⟨B,y,k⟩ := h.leading rfl c j m
  obtain ⟨T,b₁,b₂,b₃⟩ := t.realize (by unfold n;omega) y
  have g : T ∈ sections v (twist b (d+1)) := by
    rw [mem_sections]
    refine ⟨b₁.trans ?_,b₂⟩
    simp only [twist,Nat.cast_add,Nat.cast_one]
    unfold n
    omega
  have a' := sections_mul s.effective.1 (twist_degree b (d+1) l) s.mem g
  have u' : a + twist b (d+1) = twist (a+b) (d+1) := by
    simpa using (twist_add a b 0 (d+1)).symm
  rw [u'] at a'
  obtain ⟨g₁,g₂⟩ := mem_sections.mp ((sections _ _).sub_mem u a')
  rw [z,← add_assoc] at g₁
  have h₁ : top (f.totalDegree+n+1) (P-f*T) = 0 := by
    rw [add_assoc,map_sub,top_mul le_rfl b₁,b₃,k,sub_self]
  refine mem_W.mpr ⟨P-f*T,mem_sections.mpr ⟨?_,g₂⟩,?_⟩
  · apply (drop_degree g₁ h₁).trans
    simp only [twist,Prod.fst_add]
    have := s.degree
    unfold n
    omega
  rw [map_sub,map_mul,res_zero.mpr (dvd_refl f),zero_mul,sub_zero]

theorem Direction.strict (h : Direction f w) (s : Actual v a f) (l : 0 ≤ b.1)
    (t : Full v b) : Strict (layer v f (a+b)) (res f (vanishAt w)) :=
  ⟨layer_mono _ _ _,fun z => linear_up (add_nonneg s.effective.1 l) z,
    fun p q => h.drop s l t p q⟩

end
end EPI.Incidence.Coble.Torsion
