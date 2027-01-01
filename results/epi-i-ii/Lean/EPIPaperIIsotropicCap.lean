import EPIPaperISignedNefBoundary

/-! I, Corollary 9.5. Uniform exactness and strict nefness on a
smaller closed cap around any admissible centre. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble EPI.Quartet.Asymptotic
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}
open EPI.Ten.Nagata

def closedCap (x : Fin 10 → ℝ) (δ : ℝ) :=
  fullSphere (Fin 10) ∩ {y | radius (x-y) ≤ δ}

theorem cap_inside (m : sphereOpen U) (a : x ∈ U) (s : 3 < ∑ i, x i) :
    ∃ δ : ℝ, 0 < δ ∧ closedCap x δ ⊆ U ∩ {w | 3 < ∑ i, w i} := by
  obtain ⟨V,o,e⟩ := m.2
  rw [e] at a ⊢
  let W := V ∩ {w : Fin 10 → ℝ | 3 < ∑ i, w i}
  have h : IsOpen W := o.inter (isOpen_lt continuous_const
    (continuous_finsetSum _ (fun i _ => continuous_apply i)))
  have ha : x ∈ W := ⟨a.2,s⟩
  have j : ∀ y ∈ fullSphere (Fin 10) \ W, 0 < radius (x-y) :=
    fun _ y => chord_positive fun t => y.2 (t ▸ ha)
  obtain ⟨r,g,f⟩ := (compact_sphere.diff h).exists_forall_le'
    (continuous_radius.comp (continuous_const.sub continuous_id)).continuousOn j
  refine ⟨r/2,half_pos g,fun y b => ?_⟩
  have c : y ∈ W := by
    by_contra n
    exact (half_lt_self g).not_ge ((f y ⟨b.1,n⟩).trans b.2)
  exact ⟨⟨b.1,c.1⟩,c.2⟩

theorem strict_cap (h : asymptoticCone L U) (a : x ∈ U) (s : 3 < ∑ i, x i)
    (v : ∀ n D, planeDim n P D = genericDim n D) :
    ∃ δ : ℝ, 0 < δ ∧ (∃ M, exactThroughout L (closedCap x δ) M) ∧
      ∀ w ∈ closedCap x δ, StrictlyNef P 1 w ∧ (1,w) ∈ frontier (nefCone P) ∧
        1 - (∑ i, w i^2) = 0 := by
  obtain ⟨δ,d,q⟩ := cap_inside h.1 a s
  have b : IsCompact (closedCap x δ) := compact_sphere.inter_right
    (isClosed_le (continuous_radius.comp (continuous_const.sub continuous_id)) continuous_const)
  refine ⟨δ,d,h.2 _ b (fun _ l => (q l).1),fun w l => ?_⟩
  have c := strictly_nef_of_cone h (q l).1 v (q l).2
  exact ⟨c,frontier_of_nef c.nef l.1,sub_eq_zero.mpr ((sphere_equiv w).mp l.1).symm⟩

def equalUnit : Fin 10 → ℝ := fun _ => 1/Real.sqrt 10

theorem equal_sum : 3 < ∑ i, equalUnit i := by
  simp only [equalUnit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_div_assoc,mul_one]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]

theorem equal_cap (h : asymptoticCone L U) (a : equalUnit ∈ U)
    (v : ∀ n D, planeDim n P D = genericDim n D) :
    ∃ δ : ℝ, 0 < δ ∧ (∃ M, exactThroughout L (closedCap equalUnit δ) M) ∧
      ∀ w ∈ closedCap equalUnit δ, StrictlyNef P 1 w ∧ (1,w) ∈ frontier (nefCone P) ∧
        1 - (∑ i, w i^2) = 0 :=
  strict_cap h a equal_sum v

end
end EPI.Directional
