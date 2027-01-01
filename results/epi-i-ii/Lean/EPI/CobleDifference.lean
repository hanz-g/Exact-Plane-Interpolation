import EPI.CoblePooled

/-! The simultaneous interpolation zeros remove precisely n dimensions. The resulting target has dimension 1 + Z², one less than the elementary source bound. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem reorder_twists (b z : Div) : b + (z+canonical) = b+canonical+z := by abel

theorem Window.difference [IsAlgClosed K] (h : Window v a z f b n) (p : Prime f)
    (s : j ∈ sections v J) (d : 3 ≤ z.1) (t : Kdot z = 0) (u : 0 ≤ norm z) :
    ∃ x ∈ sections v z, ∃ y ∈ sections v (z+canonical),
      (x ≠ 0 ∨ y ≠ 0) ∧ f ∣ x^2-j*y^2 := by
  let := in_domain p
  obtain ⟨E,vE,q,m,nq,w,g,e,hq,hw⟩ := h.ratio p s
  let N := W v f (b+canonical+z)
  let M := sections v z × sections v (z+canonical)
  let L : M →ₗ[K] Coord f :=
    ((LinearMap.mulLeft K q).comp ((restrictTo v f z).comp (LinearMap.fst K _ _))) -
    ((LinearMap.mulLeft K w).comp ((restrictTo v f (z+canonical)).comp (LinearMap.snd K _ _)))
  have B : ∀ x : M, L x ∈ N := by
    intro x
    have k := h.degree
    apply N.sub_mem
    · exact restriction_mul (shifted_pos k) (by omega : 0 ≤ z.1) m
        (mem_W.mpr ⟨_,x.1.property,rfl⟩)
    have r := restriction_mul (by omega : 0 ≤ b.1) (shifted_pos d) g
      (mem_W (f:=f) |>.mpr ⟨_,x.2.property,rfl⟩)
    rw [reorder_twists] at r
    exact r
  have l : finrank K N < n + finrank K M := by
    have ub := two_spaces v d t
    unfold N M
    rw [h.sum,finrank_prod]
    omega
  have H (x : M) (i : Fin n) : E i (L x) = 0 := by
    change E i (q*res f x.1.val - w*res f x.2.val) = 0
    rw [map_sub,map_mul,map_mul,hq,hw,zero_mul,zero_mul,sub_zero]
  obtain ⟨⟨x,y⟩,q₀,v₀⟩ := vE.small_kernel L B H l
  refine ⟨x.val,x.property,y.val,y.property,?_,?_⟩
  · by_contra! k
    exact q₀ (Prod.ext (Subtype.ext k.1) (Subtype.ext k.2))
  rw [← res_zero,map_sub,map_mul,map_pow,map_pow]
  exact norm_eq nq e v₀

end
end EPI.Incidence.Coble
