import EPIPaperICommonPlumbingEvaluate

/-! I, §7.1. Flatness and the two prescribed branches give the entire node presentation. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. The induced closed-fibre projection agrees on every power series. -/
abbrev Ambient (K : Type u) [Field K] := MvPowerSeries (Fin 2) (PowerSeries K)

def reduction (K : Type u) [Field K] : Ambient K →+* SpecialChart K :=
  (specialize K).comp (MvPowerSeries.map constantCoeff)

variable {φ : Ambient K →+* A} {f : A →+* SpecialChart K}

theorem reduction_variable (i : Fin 2) :
    reduction K (MvPowerSeries.X i) = axis K i := by
  rw [reduction,RingHom.comp_apply,MvPowerSeries.map_X]; rfl

theorem reduction_eq
    (h : ∀ a : PowerSeries K,
      f (φ (MvPowerSeries.C a)) = specialize K (MvPowerSeries.C (constantCoeff a)))
    (v : ∀ i, f (φ (MvPowerSeries.X i)) = axis K i) : f.comp φ = reduction K := by
  have : IsHausdorff (maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have e (j : Fin 2) : (nodeBranch K j).toRingHom.comp (f.comp φ) =
      (nodeBranch K j).toRingHom.comp (reduction K) := by
    apply two_ext (J:=maximalIdeal (PowerSeries K))
    · intro a
      simp only [RingHom.comp_apply,h,reduction,MvPowerSeries.map_C]
    · intro i
      simp only [RingHom.comp_apply,v,reduction_variable]
    intro i
    change nodeBranch K j (reduction K (MvPowerSeries.X i)) ∈ maximalIdeal (PowerSeries K)
    rw [reduction_variable]
    by_cases q : j = i
    · rw [q,same_axis,PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.mem_span_singleton_self _
    rw [other_axis q]
    exact zero_mem _
  exact RingHom.ext fun p => nodeBranch_ext (DFunLike.congr_fun (e 0) p)
    (DFunLike.congr_fun (e 1) p)
end

section
/-! I, §7.1. Reduction of the relation and division by the disk parameter. -/
abbrev relation (c : PowerSeries K) : Ambient K :=
  MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.C c

theorem strip_reduction {c : PowerSeries K} (h : X ∣ c)
    {p : Ambient K} (e : reduction K p = 0) :
    ∃ a b : Ambient K, p = relation c * a + MvPowerSeries.C X * b := by
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show specialize K (MvPowerSeries.map constantCoeff p) = 0 from e))
  let a : Ambient K := MvPowerSeries.map C q
  have ha : MvPowerSeries.map constantCoeff a = q := by
    ext d
    rw [MvPowerSeries.coeff_map,show a = MvPowerSeries.map C q from rfl,
      MvPowerSeries.coeff_map,constantCoeff_C]
  have he : MvPowerSeries.map constantCoeff (p - relation c * a) = 0 := by
    rw [map_sub,map_mul,ha,hq,relation,map_sub,map_mul,MvPowerSeries.map_X,
      MvPowerSeries.map_X,MvPowerSeries.map_C,X_dvd_iff.mp h,map_zero,sub_zero,parameter,sub_self]
  have t : MvPowerSeries.C X ∣ p - relation c * a := by
    rw [MvPowerSeries.C_dvd_iff_dvd_coeff]
    intro i
    rw [X_dvd_iff,← MvPowerSeries.coeff_map,he,map_zero]
  obtain ⟨b,hb⟩ := t
  exact ⟨a,b,by rw [← hb];abel⟩
end

section
/-! I, §7.1. No hidden relations after the closed-fibre calculation. -/
variable {φ : Ambient K →+* A} {f : A →+* SpecialChart K} {c : PowerSeries K}

/-- Flatness lets us cancel the disk parameter after subtracting a multiple
of the equation. Nakayama applied to the kernel then rules out extra relations. -/
theorem no_more_relations (h : X ∣ c) (e : f.comp φ = reduction K)
    (v : φ (relation c) = 0)
    (reg : ∀ a, φ (MvPowerSeries.C X) * a = 0 → a = 0) :
    RingHom.ker φ = Ideal.span {relation c} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v))
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (ringJacobson_eq_maximalIdeal (Ambient K)).ge
  intro p hp
  rw [RingHom.mem_ker] at hp
  obtain ⟨a,b,rfl⟩ := strip_reduction h (p:=p) (by
    rw [← e,RingHom.comp_apply,hp,map_zero])
  rw [map_add,map_mul,map_mul,v,zero_mul,zero_add] at hp
  have m : MvPowerSeries.C X ∈ maximalIdeal (Ambient K) := by
    intro u
    have t := u.map MvPowerSeries.constantCoeff
    rw [MvPowerSeries.constantCoeff_C] at t
    have s := t.map constantCoeff
    rw [constantCoeff_X] at s
    exact not_isUnit_zero s
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,_,
    Submodule.smul_mem_smul m (show b ∈ RingHom.ker φ from reg _ hp),rfl⟩
end

section
/-! I, §7.1. An isomorphism of the entire completed algebra with a disk node. -/
open TauCeti CompletedNodeAlgebra
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
variable [IsLocalRing A] [IsNoetherianRing A] {x y : A} [IsAdicComplete (maximalIdeal A) A]
variable {c : PowerSeries K}

/-- A presentation over the disk, with the two specified generators. -/
structure Presented (r : PowerSeries K →+* A) (x y : A) (c : PowerSeries K) where
  e : CompletedNodeAlgebra (PowerSeries K) c ≃+* A
  base : ∀ a, e (algebraMap (PowerSeries K) _ a) = r a
  first : e (coord c 0) = x
  second : e (coord c 1) = y

theorem Cut.present (d : Cut r f)
    (h : ∀ a, f (r a) = specialize K (MvPowerSeries.C (constantCoeff a)))
    (reg : ∀ a, r X * a = 0 → a = 0)
    (u : f x = axis K 0) (v : f y = axis K 1)
    (t : X ∣ c) (p : x * y = r c) : Nonempty (Presented r x y c) := by
  obtain ⟨φ,s,w,l,k⟩ := d.presentation u v
  have base (a : PowerSeries K) : φ (MvPowerSeries.C a) = r a :=
    DFunLike.congr_fun w a
  have e : f.comp φ = reduction K := by
    apply reduction_eq (fun a => by rw [base,h])
    intro i
    fin_cases i
    · exact (congrArg f l).trans u
    exact (congrArg f k).trans v
  have ker := no_more_relations t e (by
    rw [relation,map_sub,map_mul,l,k,p,base,sub_self]) (by rw [base]; exact reg)
  exact ⟨⟨(Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective s),
    base,l,k⟩⟩
end

end
end EPI.FastChain.Plumbing
