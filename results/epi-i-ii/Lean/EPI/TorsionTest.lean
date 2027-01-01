import EPI.TorsionCorrection

/-! The two-term square matrix for a twist. Its kernel consists of the sections staying in the lower degree after multiplication. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
    {U V : ℕ → Submodule K T} {x g y : T} {d n : ℕ}

def test (U : ℕ → Submodule K T) (x : T) (d : ℕ) : U d × U d →ₗ[K] T :=
  ((LinearMap.mulLeft K (x^d)).comp ((U d).subtype.comp (LinearMap.fst _ _ _))) -
    (U d).subtype.comp (LinearMap.snd _ _ _)

def image (U : ℕ → Submodule K T) (x : T) (d : ℕ) := LinearMap.range (test U x d)

instance image_finite (U : ℕ → Submodule K T) (x : T) (d : ℕ) [Module.Finite K (U d)] :
    Module.Finite K (image U x d) := by unfold image; infer_instance

theorem mem_image : y ∈ image U x d ↔ Hit U x d y := by
  constructor
  · rintro ⟨⟨⟨r,l⟩,⟨s,t⟩⟩,rfl⟩
    exact ⟨_,l,_,t,rfl⟩
  rintro ⟨r,l,s,t,rfl⟩
  exact ⟨(⟨_,l⟩,⟨_,t⟩),rfl⟩

def Remains (U : ℕ → Submodule K T) (x : T) (d : ℕ) (g : T) :=
  g ∈ U d ∧ x^d*g ∈ U d

def Defect (U : ℕ → Submodule K T) (x : T) (d : ℕ) :=
  ∃ g, Remains U x d g ∧ g ≠ 0

def Simple (U : ℕ → Submodule K T) (x : T) (d : ℕ) (g : T) :=
  ∀ ⦃r⦄, Remains U x d r → ∃ c : K, r = c • g

theorem image_rank [Module.Finite K (U d)] :
    finrank K (image U x d) + finrank K (LinearMap.ker (test U x d)) =
      2 * finrank K (U d) := by
  rw [image,LinearMap.finrank_range_add_finrank_ker,Module.finrank_prod,two_mul]

theorem mem_kernel {q : U d × U d} : q ∈ LinearMap.ker (test U x d) ↔
    x^d*q.1.val = q.2.val := by
  rw [LinearMap.mem_ker]
  exact sub_eq_zero

theorem Defect.low [Module.Finite K (U d)] (h : Defect U x d) :
    finrank K (image U x d) < 2*finrank K (U d) := by
  obtain ⟨g,t,p⟩ := h
  let q : U d × U d := (⟨g,t.1⟩,⟨_,t.2⟩)
  have k : LinearMap.ker (test U x d) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨q,mem_kernel.mpr rfl,fun e => p (congrArg (fun v : U d × U d => v.1.val) e)⟩
  have := mt Submodule.finrank_eq_zero.mp k
  have := image_rank (U:=U) (x:=x) (d:=d)
  omega

theorem Simple.rank (h : Simple U x d g) (m : Remains U x d g) (e : g ≠ 0)
    [Module.Finite K (U d)] :
    finrank K (image U x d) + 1 = 2*finrank K (U d) := by
  let q : U d × U d := (⟨g,m.1⟩,⟨_,m.2⟩)
  have eq : LinearMap.ker (test U x d) = K ∙ q := by
    refine le_antisymm ?_ (by rw [Submodule.span_singleton_le_iff_mem];exact mem_kernel.mpr rfl)
    intro v t
    have l := mem_kernel.mp t
    obtain ⟨c,w⟩ := h (r:=v.1.val) ⟨v.1.property,l.symm ▸ v.2.property⟩
    refine Submodule.mem_span_singleton.mpr ⟨c,Prod.ext (Subtype.ext w.symm) (Subtype.ext ?_)⟩
    change c • (x^d*g) = v.2.val
    rw [← l,w,mul_smul_comm]
  have n : q ≠ 0 := fun t => e (congrArg (fun v : U d × U d => v.1.val) t)
  rw [← image_rank (x:=x) (U:=U) (d:=d),eq,finrank_span_singleton n]

end
end EPI.Incidence.Coble.Torsion
