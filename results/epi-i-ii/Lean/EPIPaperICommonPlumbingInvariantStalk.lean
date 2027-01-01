import EPIPaperICommonPlumbingRootSubstitution
import EPIPaperIActualTwistedCharacterGraph

/-! I, §7.1. Identify the completed stalk with the entire invariant ring inside the regular chart, respecting both original branch coordinates. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. In the full completed ring every invariant is reached by the coarse substitution. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}

theorem Substitution.fixed (s : Substitution q m) (h : IsPrimitiveRoot ξ m)
    (hm : m ≠ 0) (p : Ambient K) : cyclicAction ξ (s.φ p) = s.φ p := by
  have e : (cyclicAction ξ).comp s.φ = s.φ := by
    apply two_ext (J:=chartIdeal K)
    · intro a
      rw [RingHom.comp_apply,s.base]
      exact reparam_fixed q h hm a
    · intro i
      have hv : cyclicScalars ξ i ^ m = 1 := by
        unfold cyclicScalars
        split
        · exact h.pow_eq_one
        rw [inv_pow,h.pow_eq_one,inv_one]
      rw [RingHom.comp_apply,s.variable_eq,map_pow,cyclic_X,smul_pow,hv,one_smul]
    intro i
    rw [s.variable_eq]
    exact chart_pow i hm
  exact DFunLike.congr_fun e p

theorem Substitution.image (s : Substitution q m) (h : IsPrimitiveRoot ξ m)
    (hm : m ≠ 0) (p : CompletedChart K) :
    (∃ b, s.φ b = p) ↔ cyclicAction ξ p = p := by
  constructor
  · rintro ⟨b,rfl⟩
    exact s.fixed h hm b
  intro e
  obtain ⟨a,ha,_⟩ := (coarse_invariant_normal_form h hm p).mp e
  refine ⟨∑ k : Fin m, MvPowerSeries.C q.toPowerSeries ^ k.val *
    MvPowerSeries.map C (a k),?_⟩
  rw [ha,coarseSum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,s.base,reparam_root,s.expands hm,coarsePiece]
end

section
/-! I, §7.1. Uniformization in the original completed stalk with its two specified special arcs. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}
open TauCeti.CompletedNodeAlgebra
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K} {x y : A}

/-- The map from one completed stalk to its regular chart, with the
actual reduction homomorphism fixed on both branches. -/
structure Uniformization (r : PowerSeries K →+* A) (f : A →+* SpecialChart K)
    (x y : A) (m : ℕ) where
  nz : m ≠ 0
  q : FormalCoordinate K
  φ : A →+* CompletedChart K
  inj : Function.Injective φ
  image : ∀ {ξ : K}, IsPrimitiveRoot ξ m → ∀ p, (∃ a, φ a = p) ↔ cyclicAction ξ p = p
  base : ∀ a, φ (r a) = reparam q a
  left : φ x = MvPowerSeries.X 0 ^ m
  right : φ y = MvPowerSeries.X 1 ^ m
  cut : ∀ a, specialize K (φ a) = nodeCover K nz (f a)

def Presented.projection (p : Presented r x y c) : Ambient K →+* A :=
  p.e.toRingHom.comp (Ideal.Quotient.mk _)

theorem Presented.project (p : Presented r x y c) :
    Function.Surjective p.projection ∧ (∀ a, p.projection (MvPowerSeries.C a) = r a) ∧
    p.projection (MvPowerSeries.X 0) = x ∧ p.projection (MvPowerSeries.X 1) = y :=
  ⟨p.e.surjective.comp Ideal.Quotient.mk_surjective,p.base,p.first,p.second⟩

theorem Presented.special (p : Presented r x y c)
    (k : ∀ a, f (r a) = specialize K (MvPowerSeries.C (constantCoeff a)))
    (l : f x = axis K 0) (u : f y = axis K 1) :
    f.comp p.projection = reduction K := by
  obtain ⟨_,b,w,t⟩ := p.project
  apply reduction_eq (fun a => by rw [b,k])
  intro i
  fin_cases i
  · exact (congrArg f w).trans l
  exact (congrArg f t).trans u
end

section
/-! I, §7.1. The invariant subring is the given stalk; its two reductions agree exactly with the normalization parameters. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}
open TauCeti.CompletedNodeAlgebra
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K} {x y : A}

theorem Presented.uniformize [CharZero K] [IsAlgClosed K] (p : Presented r x y c)
    (k : ∀ a, f (r a) = specialize K (MvPowerSeries.C (constantCoeff a)))
    (l : f x = axis K 0) (u : f y = axis K 1) (hm : m ≠ 0)
    (e : ∃ w, IsUnit w ∧ c = X^m * w) : Nonempty (Uniformization r f x y m) := by
  obtain ⟨q,hq⟩ := disk_coordinate hm e
  obtain ⟨s⟩ := chart_substitution q hm
  let I := Ideal.span {relation c}
  have t : RingHom.ker s.φ = I := s.kernel hm hq
  have w : ∀ a ∈ I, s.φ a = 0 := fun _ ha => t.ge ha
  let π := Ideal.Quotient.lift I s.φ w
  let ψ := π.comp p.e.symm.toRingHom
  have incl : Function.Injective π := RingHom.lift_injective_of_ker_le_ideal I w t.le
  have d (a : Ambient K) : ψ (p.projection a) = s.φ a := by
    change π (p.e.symm (p.e _)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨onto,b₀,b₁,b₂⟩ := p.project
  refine ⟨⟨hm,q,ψ,incl.comp p.e.symm.injective,?_,?_,?_,?_,?_⟩⟩
  · intro ξ h a
    rw [← s.image h hm]
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨z,rfl⟩ := onto b
      exact ⟨z,(d z).symm⟩
    rintro ⟨z,rfl⟩
    exact ⟨_,d z⟩
  · intro a
    rw [← b₀,d,s.base]
  · rw [← b₁,d,s.variable_eq]
  · rw [← b₂,d,s.variable_eq]
  intro a
  obtain ⟨z,rfl⟩ := onto a
  rw [d,s.special hm,← p.special k l u,RingHom.comp_apply]
end

section
/-! I, §7.1. The disk ideal and both branch readings are independent of the choice of root coordinate. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}
open TauCeti.CompletedNodeAlgebra
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K} {x y : A}

theorem Uniformization.uniformizer (d : Uniformization r f x y m) :
    d.φ (r d.q.toPowerSeries) = parameter K := (d.base _).trans (reparam_root _)

theorem Uniformization.same_parameter (d : Uniformization r f x y m) :
    Associated (d.φ (r X)) (parameter K) := by
  rw [← d.uniformizer]
  have e : Associated X d.q.toPowerSeries :=
    ⟨d.q.isUnit_mk_coeff_succ.unit,d.q.toPowerSeries_eq_X_mul.symm⟩
  exact (e.map r).map d.φ

theorem Uniformization.axes (d : Uniformization r f x y m) (i : Fin 2) (a : A) :
    branch K i (d.φ a) = expand m d.nz (nodeBranch K i (f a)) := by
  rw [← nodeBranch_mk,d.cut,nodeCover_branch]

theorem Uniformization.kernel (d : Uniformization r f x y m) (a : A) :
    d.φ (r X) ∣ d.φ a ↔ f a = 0 := by
  rw [d.same_parameter.dvd_iff_dvd_left,← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem]
  change specialize K (d.φ a) = 0 ↔ _
  rw [d.cut,← map_zero (nodeCover K d.nz),(nodeCover_injective d.nz).eq_iff,map_zero]
end

end
end EPI.FastChain.Plumbing
