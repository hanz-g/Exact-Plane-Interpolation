import EPIPaperICommonNodeTotalCharacter

/-! I, §7.5. Reduce an entire completed frame and read the two coarse branches. Exactly the mismatches obstruct lifting, and all ambiguities are parameter multiples. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! For all characters simultaneously, reduction modulo the smoothing parameter identifies the full special frame with the quotient of the total frame. -/
variable {ι : Type*} (s : NodeFrame K ι)

abbrev NodeFrame.TotalSections := (i : ι) → completeWeight s.ξ (s.R i)

def NodeFrame.shift : s.TotalSections →ₗ[K] s.TotalSections :=
  LinearMap.pi fun i => (timesParameter s.h s.hm (s.R i)).comp (LinearMap.proj i)

def NodeFrame.reduce : s.TotalSections →ₗ[K] s.LocalSections :=
  LinearMap.pi fun i => (restrictWeight s.h s.hm (s.R i)).comp (LinearMap.proj i)

theorem NodeFrame.shift_injective : Function.Injective s.shift := by
  intro a b e
  exact funext fun i => timesParameter_injective s.h s.hm (s.R i) (congrFun e i)

theorem NodeFrame.reduce_surjective : Function.Surjective s.reduce := by
  intro u
  choose a w using fun i => restrictWeight_surjective s.h s.hm (s.R i) (u i)
  exact ⟨a,funext w⟩

theorem NodeFrame.reduce_kernel : LinearMap.ker s.reduce = LinearMap.range s.shift := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have p (i : ι) : x i ∈ LinearMap.range (timesParameter s.h s.hm (s.R i)) := by
      rw [← restrictWeight_kernel,LinearMap.mem_ker]
      exact congrFun h i
    choose y f using p
    exact ⟨y,funext f⟩
  rintro ⟨y,rfl⟩
  funext i
  apply (LinearMap.mem_ker (f:=restrictWeight s.h s.hm (s.R i))).mp
  rw [restrictWeight_kernel]
  exact ⟨y i,rfl⟩

def NodeFrame.specialEquiv : (s.TotalSections ⧸ LinearMap.range s.shift) ≃ₗ[K] s.LocalSections :=
  (Submodule.quotEquivOfEq _ _ s.reduce_kernel.symm).trans
    (s.reduce.quotKerEquivOfSurjective s.reduce_surjective)

theorem NodeFrame.specialEquiv_mk (x : s.TotalSections) :
    s.specialEquiv (Submodule.Quotient.mk x) = s.reduce x := rfl
end

section
/-! Exactness directly from a total equivariant section to the two branch series. The mismatch is the only lifting obstruction and the ambiguity is exactly the parameter multiple. -/
variable {ι : Type*} (s : NodeFrame K ι)

def NodeFrame.limitRead : s.TotalSections →ₗ[K] PairOfGerms K ι :=
  s.readSeries.comp s.reduce

theorem NodeFrame.limitRead_iff (u : s.TotalSections) (f g : ι → PowerSeries K) :
    s.limitRead u = (f,g) ↔ s.OnNode f g (fun i => specialize K (u i).val) :=
  s.readSeries_iff _ _ _

theorem NodeFrame.limitRead_kernel :
    LinearMap.ker s.limitRead = LinearMap.range s.shift := by
  rw [← s.reduce_kernel]
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact (map_eq_zero_iff s.readSeries s.readSeries_injective)

theorem NodeFrame.limitRead_range :
    LinearMap.range s.limitRead = LinearMap.ker s.mismatch := by
  rw [← s.range_readSeries]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr s.reduce_surjective)

theorem NodeFrame.lift_iff (p : PairOfGerms K ι) :
    (∃ f : s.TotalSections, s.limitRead f = p) ↔ s.mismatch p = 0 := by
  change p ∈ LinearMap.range s.limitRead ↔ _
  rw [s.limitRead_range,LinearMap.mem_ker]

theorem NodeFrame.same_limit_iff (f g : s.TotalSections) :
    s.limitRead f = s.limitRead g ↔ ∃ t, f = g + s.shift t := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,s.limitRead_kernel]
  constructor
  · rintro ⟨t,k⟩
    exact ⟨t,by rw [k,add_sub_cancel]⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,(add_sub_cancel_left _ _).symm⟩
end

end
end EPI.Incidence.Coble.TwistedNode
