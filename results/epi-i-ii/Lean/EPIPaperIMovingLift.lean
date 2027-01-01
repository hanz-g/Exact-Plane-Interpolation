import EPIPaperIMovingIncidence

/-! Away from zero the extra equations are redundant. This gives the actual quotient rank, even when the projection is not injective. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

namespace Motion
variable (F : Motion K W H J k) (p : V →ₗ[K] H)

theorem rescale (t : K) (w : W) :
    F.mid t (F.proj t w) = t^(k+1) • F.head t w := by
  funext i
  change t^(k-i.val) * F.jet i (F.proj t w) = t^(k+1) * F.head t w i
  rw [F.mid_eq,← mul_assoc,← pow_add,show k-i.val+(i.val+1)=k+1 by omega]

def second (t : K) : ker (F.system p t) →ₗ[K] V := (snd K W V).domRestrict _

theorem covers (t : K) :
    ker ((range (F.proj t)).mkQ.comp p) ≤ range (F.second p t) := by
  intro v hv
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨w,hw⟩ := hv
  refine ⟨⟨(-(t^(k+1) • w),v),?_⟩,?_⟩
  · rw [LinearMap.mem_ker,apply_system,← hw,rescale,low_eq]
    simp
  · rfl

theorem projection [FiniteDimensional K W] [FiniteDimensional K V] {t : K} (h : t ≠ 0) :
    finrank K (ker (F.proj t)) ≤ finrank K (ker (F.second p t)) := by
  let L : W →ₗ[K] W × V := inl K W V
  have j (w : ker (F.proj t)) : L w.val ∈ ker (F.system p t) := by
    have hw := LinearMap.mem_ker.mp w.property
    have h₁ := (F.rescale t w.val).symm
    have h₂ := (F.low_eq t w.val).symm
    rw [hw,map_zero] at h₁ h₂
    have u := (smul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ h)
    have l := (smul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ h)
    change (w.val,(0:V)) ∈ ker (F.system p t)
    rw [LinearMap.mem_ker,apply_system,hw,u,l]
    simp
  let f := (L.domRestrict (ker (F.proj t))).codRestrict (ker (F.system p t)) j
  let g := f.codRestrict (ker (F.second p t)) (fun _ => LinearMap.mem_ker.mpr rfl)
  have i : Function.Injective g := by
    intro a b e
    exact Subtype.ext (congrArg (fun y : ker (F.second p t) => y.val.val.1) e)
  exact LinearMap.finrank_le_finrank_of_injective i

end Motion

end
end EPI.MovingZero
