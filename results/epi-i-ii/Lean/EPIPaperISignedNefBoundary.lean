import EPIPaperIOutwardEffective
import EPIPaperIStrictConeInterior

/-! The full signed numerical nef cone is closed. The degree bound
places every isotropic nef class on its frontier. It applies to the
entire closure of an asymptotic cone of directions. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble EPI.Quartet.Asymptotic
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}

def nefCone (P : Fin 10 → K × K) : Set (ℝ × (Fin 10 → ℝ)) :=
  {a | Nef P a.1 a.2}

theorem nef_closed (P : Fin 10 → K × K) : IsClosed (nefCone P) := by
  unfold nefCone Nef
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold pairing
  fun_prop

theorem frontier_of_nef (h : Nef P r x) (e : radius x = r) :
    (r,x) ∈ frontier (nefCone P) := by
  refine ⟨subset_closure (show (r,x) ∈ nefCone P from h),?_⟩
  intro m
  have a : Tendsto (fun t : ℝ => (t,x)) (𝓝[<] r) (𝓝 (r,x)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  obtain ⟨t,g,l⟩ := ((a.eventually_mem (mem_interior_iff_mem_nhds.mp m)).and
    (eventually_mem_nhdsWithin (s:=Set.Iio r))).exists
  exact (show t < r from l).not_ge (e.ge.trans (nef_radius (P:=P) (r:=t) (x:=x) g))

theorem nef_rim (h : asymptoticCone L U) (a : x ∈ closure U)
    (v : ∀ n D, planeDim n P D = genericDim n D) :
    Nef P (1:ℝ) x ∧ radius x = 1 ∧ (1,x) ∈ frontier (nefCone P) := by
  have m : Continuous (fun w : Fin 10 → ℝ => ((1:ℝ),w)) :=
    continuous_const.prodMk continuous_id
  have n : Nef P (1:ℝ) x := closure_minimal
    (t:= (fun w => ((1:ℝ),w)) ⁻¹' (nefCone P))
    (fun _ l => nef_of_asymptotic_cone h l v) ((nef_closed P).preimage m) a
  have q : radius x = 1 := closure_minimal
    (t:=fullSphere (Fin 10)) (fun _ l => (h.1.1 l).2) compact_sphere.isClosed a
  exact ⟨n,q,frontier_of_nef n q⟩

end
end EPI.Directional
