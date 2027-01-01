import BiranIISmoothAtlasGluing

/-! Degree zero of the Čech complex: the linear space of local
    coefficients agreeing after restriction to each pairwise overlap. -/
namespace BiranII
open Module
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]

structure CoefficientChart (K L : Type*) [Field K] [Field L] [Algebra K L] where
  regular : Submodule K L
  frame : L
  unit : frame ≠ 0

variable (R : ρ → CoefficientChart K L)

def cechDelta : (ρ → L) →ₗ[K] (ρ × ρ → L) :=
  LinearMap.pi fun ij =>
    (LinearMap.mulRight K (R ij.2).frame).comp (LinearMap.proj ij.1) -
      (LinearMap.mulRight K (R ij.1).frame).comp (LinearMap.proj ij.2)

def cechZero : Submodule K (ρ → L) :=
  Submodule.pi Set.univ (fun i => (R i).regular) ⊓ LinearMap.ker (cechDelta R)

theorem mem_cech_zero (u : ρ → L) :
    u ∈ cechZero R ↔ (∀ i, u i ∈ (R i).regular) ∧
      ∀ i j, u i * (R j).frame = u j * (R i).frame := by
  rw [cechZero,Submodule.mem_inf,Submodule.mem_pi,LinearMap.mem_ker,funext_iff]
  simp only [Set.mem_univ,forall_const,Prod.forall]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero)

def legSections : Submodule K L :=
  ⨅ i, ((R i).regular.comap (LinearMap.mulRight K (R i).frame))

theorem mem_legs (z : L) :
    z ∈ legSections R ↔ ∀ i, z * (R i).frame ∈ (R i).regular := by
  rw [legSections,Submodule.mem_iInf]
  rfl

end
end BiranII
