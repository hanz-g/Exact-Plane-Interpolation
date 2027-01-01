import EPIPaperICommonPlumbingPresentation
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import EPIPaperICommonNodePowerCover
import EPIPaperIActualTwistedCoarseNormalForm
import EPIPaperIActualTwistedRegularChart

/-! I, §7.1. Change the disk coordinate in each completed chart to absorb the unit while retaining both special axes. Compute the full substitution kernel. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. Absorb the unit by a change of disk parameter fixing both branch coordinates. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}

/-- Normalize the *parameter*, thereby retaining both marked branch
coordinates without any change, even on their first infinitesimal jets. -/
theorem disk_coordinate [IsAlgClosed K] [CharZero K] (hm : m ≠ 0)
    (e : ∃ w, IsUnit w ∧ c = X^m * w) :
    ∃ q : FormalCoordinate K, q.toPowerSeries^m = c := by
  obtain ⟨w,hw,rfl⟩ := e
  have : IsAdicComplete (maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff w) (Nat.pos_of_ne_zero hm)
  have u : IsUnit r := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact (hw.map constantCoeff).ne_zero (by rw [← hr,h,zero_pow hm])
  have t : IsUnit (m : PowerSeries K) := by
    rw [isUnit_iff_constantCoeff,map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)
  have p : residue (PowerSeries K) (C r) ^ m = residue (PowerSeries K) w := by
    rw [← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
      PowerSeries.maximalIdeal_eq_span_X,Ideal.mem_span_singleton,X_dvd_iff,
      map_sub,map_pow,constantCoeff_C,hr,sub_self]
  obtain ⟨v,hv,_⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq t (u.map C) p
  have k : IsUnit (constantCoeff v) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact (hw.map constantCoeff).ne_zero (by rw [← hv,map_pow,h,zero_pow hm])
  exact ⟨⟨X*v,X_dvd_iff.mp (dvd_mul_right _ _),by
    rw [show 1 = 0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff]; exact k⟩,
    (mul_pow X v m).trans (by rw [hv])⟩
end

section
/-! I, §7.1. The regular chart uses the chosen formal parameter while retaining its structural map from the original disk. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}

/-- Evaluation at two topologically nilpotent chart coordinates. -/
theorem evaluate_two [IsAdicComplete I A] (s : B →+* A) (v : Fin 2 → A)
    (hv : ∀ i, v i ∈ I) :
    ∃ φ : MvPowerSeries (Fin 2) B →+* A, (∀ b, φ (MvPowerSeries.C b) = s b) ∧
      ∀ i, φ (MvPowerSeries.X i) = v i := by
  let : WithIdeal A := ⟨I⟩
  let : UniformSpace B := ⊥
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹_›
  have hs : Continuous s := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval v := MvPowerSeries.hasEval_of_mem hI hv
  refine ⟨MvPowerSeries.eval₂Hom hs ha,?_,?_⟩
  · intro b; rw [MvPowerSeries.coe_eval₂Hom,MvPowerSeries.eval₂_C]
  intro i; rw [MvPowerSeries.coe_eval₂Hom,MvPowerSeries.eval₂_X]

def reparam (q : FormalCoordinate K) : PowerSeries K →ₐ[K] CompletedChart K :=
  (parameterMap K).comp q.substAlgEquiv.symm.toAlgHom

theorem reparam_root (q : FormalCoordinate K) :
    reparam q q.toPowerSeries = parameter K := by
  change parameterMap K (q.substAlgEquiv.symm _) = _
  rw [← q.substAlgEquiv_X,AlgEquiv.symm_apply_apply]
  exact parameterMap_X K

theorem reparam_C (q : FormalCoordinate K) (a : K) :
    reparam q (C a) = MvPowerSeries.C a := (reparam q).commutes a

theorem reparam_inj (q : FormalCoordinate K) : Function.Injective (reparam q) :=
  (parameterMap_injective K).comp q.substAlgEquiv.symm.injective
end

section
/-! I, §7.1. The structural homomorphism preserves the residue field and is invariant under the whole cyclic action. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}

theorem disk_ext {J : Ideal B} [IsHausdorff J B] (f g : PowerSeries K →+* B)
    (h : ∀ a, f (C a) = g (C a)) (e : f X = g X) (t : g X ∈ J) : f = g := by
  refine RingHom.ext fun a => sub_eq_zero.mp (all_powers (I:=J) ?_)
  intro n
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [eq_X_mul_shift_add_const a,map_add,map_add,h,add_sub_add_right_eq_sub,
      map_mul,map_mul,e,← mul_sub,pow_succ']
    exact Ideal.mul_mem_mul t (ih _)

theorem reparam_cut (q : FormalCoordinate K) (a : PowerSeries K) :
    specialize K (reparam q a) = specialize K (MvPowerSeries.C (constantCoeff a)) := by
  obtain ⟨p,rfl⟩ := q.substAlgEquiv.surjective a
  rw [q.constantCoeff_substAlgEquiv]
  change specialize K (parameterMap K (q.substAlgEquiv.symm (q.substAlgEquiv p))) = _
  rw [AlgEquiv.symm_apply_apply]
  have e : specialize K (parameterMap K X) = 0 := by
    rw [parameterMap_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  nth_rw 1 [eq_X_mul_shift_add_const p]
  rw [map_add,map_mul,map_add,map_mul,e,zero_mul,zero_add]
  exact congrArg (specialize K) ((parameterMap K).commutes _)

theorem reparam_fixed (q : FormalCoordinate K) (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
    (a : PowerSeries K) : cyclicAction ξ (reparam q a) = reparam q a := by
  let J : Ideal (CompletedChart K) := Ideal.span (Set.range MvPowerSeries.X)
  have e : (regAction ξ).toRingHom.comp (parameterMap K).toRingHom =
      (parameterMap K).toRingHom := by
    apply disk_ext (J:=J)
    · exact fun x => ((regAction ξ).comp (parameterMap K)).commutes x |>.trans
        ((parameterMap K).commutes x).symm
    · change cyclicAction ξ (parameterMap K X) = parameterMap K X
      rw [parameterMap_X]
      exact cyclic_parameter_invariant h hm
    change parameterMap K X ∈ J
    rw [parameterMap_X]
    exact Ideal.mul_mem_right _ _ (show MvPowerSeries.X 0 ∈ J from Ideal.subset_span ⟨0,rfl⟩)
  exact DFunLike.congr_fun e (q.substAlgEquiv.symm a)
end

section
/-! I, §7.1. The actual two-variable substitution on the total chart restricts to pure powers on equal-characteristic coefficients. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}

structure Substitution (q : FormalCoordinate K) (m : ℕ) where
  φ : Ambient K →+* CompletedChart K
  base : ∀ a, φ (MvPowerSeries.C a) = reparam q a
  variable_eq : ∀ i, φ (MvPowerSeries.X i) = MvPowerSeries.X i ^ m

abbrev chartIdeal (K : Type u) [Field K] : Ideal (CompletedChart K) :=
  Ideal.span (Set.range MvPowerSeries.X)

theorem chart_pow (i : Fin 2) (hm : m ≠ 0) :
    MvPowerSeries.X i ^ m ∈ chartIdeal K :=
  (chartIdeal K).pow_mem_of_mem (Ideal.subset_span ⟨i,rfl⟩) _ (Nat.pos_of_ne_zero hm)

theorem chart_substitution (q : FormalCoordinate K) (hm : m ≠ 0) :
    Nonempty (Substitution q m) := by
  obtain ⟨φ,b,v⟩ := evaluate_two (I:=chartIdeal K) (reparam q).toRingHom
    (fun i => MvPowerSeries.X i ^ m) (fun i => chart_pow i hm)
  exact ⟨⟨φ,b,v⟩⟩

variable {q : FormalCoordinate K}
theorem Substitution.expands (s : Substitution q m) (hm : m ≠ 0) (p : CompletedChart K) :
    s.φ (MvPowerSeries.map C p) = MvPowerSeries.expand m hm p := by
  have e : s.φ.comp (MvPowerSeries.map C) = (MvPowerSeries.expand m hm).toRingHom := by
    apply two_ext (J:=chartIdeal K)
    · intro a
      rw [RingHom.comp_apply,MvPowerSeries.map_C,s.base,reparam_C]
      exact ((MvPowerSeries.expand m hm).commutes _).symm
    · intro i
      rw [RingHom.comp_apply,MvPowerSeries.map_X,s.variable_eq]
      exact (MvPowerSeries.expand_X m hm i).symm
    intro i
    change MvPowerSeries.expand m hm (MvPowerSeries.X i) ∈ _
    rw [MvPowerSeries.expand_X]
    exact chart_pow i hm
  exact DFunLike.congr_fun e p
end

section
/-! I, §7.1. Compatibility with the fixed special-node cover and the full kernel of the chart substitution. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}

theorem Substitution.special (s : Substitution q m) (hm : m ≠ 0) (p : Ambient K) :
    specialize K (s.φ p) = nodeCover K hm (reduction K p) := by
  let a := MvPowerSeries.map constantCoeff p
  have t : MvPowerSeries.C X ∣ p - MvPowerSeries.map C a := by
    rw [MvPowerSeries.C_dvd_iff_dvd_coeff]
    intro i
    rw [X_dvd_iff,map_sub,MvPowerSeries.coeff_map,map_sub,constantCoeff_C]
    simp [a]
  obtain ⟨b,e⟩ := t
  change _ = nodeCover K hm (specialize K a)
  rw [nodeCover_mk,← s.expands,← sub_eq_zero,← map_sub,← map_sub,e,map_mul,s.base,
    map_mul,reparam_cut,constantCoeff_X,map_zero,map_zero,zero_mul]

theorem Substitution.relation_zero (s : Substitution q m) (h : q.toPowerSeries^m = c) :
    s.φ (relation c) = 0 := by
  rw [relation,map_sub,map_mul,s.variable_eq,s.variable_eq,s.base,← h,map_pow,
    reparam_root,parameter,mul_pow,sub_self]

theorem Substitution.kernel (s : Substitution q m) (hm : m ≠ 0)
    (h : q.toPowerSeries^m = c) : RingHom.ker s.φ = Ideal.span {relation c} := by
  have v := s.relation_zero h
  have hc : X ∣ c := by
    rw [← h]
    exact (X_dvd_iff.mpr q.constantCoeff_toPowerSeries).trans (dvd_pow_self _ hm)
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v))
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (ringJacobson_eq_maximalIdeal (Ambient K)).ge
  intro p hp
  rw [RingHom.mem_ker] at hp
  obtain ⟨a,b,rfl⟩ := strip_reduction hc (p:=p) (by
    apply nodeCover_injective hm
    rw [← s.special hm,hp,map_zero,map_zero])
  have w : reparam q X ≠ 0 := (map_ne_zero_iff _ (reparam_inj q)).mpr X_ne_zero
  rw [map_add,map_mul,map_mul,v,zero_mul,zero_add,s.base] at hp
  have t : MvPowerSeries.C X ∈ maximalIdeal (Ambient K) := by
    intro z
    have u := z.map MvPowerSeries.constantCoeff
    rw [MvPowerSeries.constantCoeff_C] at u
    have i := u.map constantCoeff
    rw [constantCoeff_X] at i
    exact not_isUnit_zero i
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,_,
    Submodule.smul_mem_smul t (show b ∈ RingHom.ker s.φ from
      (mul_eq_zero.mp hp).resolve_left w),rfl⟩
end

end
end EPI.FastChain.Plumbing
