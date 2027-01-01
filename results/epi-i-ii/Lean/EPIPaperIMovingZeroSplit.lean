import EPIPaperIProjectedEvaluation

/-! Paper I, Lemma 6.2 on the split example. The last coefficient is free outside one value, even in a fixed fibre of the two-jet map. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

variable {Q : X} {d : Split K} (F : Fibres X d Q)

def FreeDirections (E : X → V →ₗ[K] Plane K) (Q : X) (B : Submodule K V) : Prop :=
  ∀ᶠ y : K in cofinite, ∃ v ∈ B, E Q v = (1,y) ∧ Nowhere E v

theorem Fibres.free {r : Triple K} (h : d.obstruction r ≠ 0) :
    FreeDirections F.E Q (ker (projected d.A r)) := by
  let c := (d.atQ (lift d.A r (axis K))).2
  let t := fun y : K => (y-c) / (d.obstruction r)
  have i : Function.Injective t := by
    intro x y e
    have g : (x-c) / d.obstruction r = (y-c) / d.obstruction r := e
    simpa only [div_left_inj₀ h,sub_left_inj] using g
  filter_upwards [i.tendsto_cofinite.eventually (F.general r h)] with y hy
  refine ⟨lift d.A r (1,t y),(mem_projected _ _ _).mpr rfl,?_,hy⟩
  rw [F.marked,plane_apply (lift d.A r) (1,t y),one_smul,map_add,map_smul,d.last]
  refine Prod.ext ?_ ?_
  · change (1:K) + t y * 0 = 1
    simp
  change c + t y * d.obstruction r = y
  rw [show t y = (y-c)/d.obstruction r from rfl,div_mul_cancel₀ _ h,add_sub_cancel]

theorem lemma_six_two_split [FiniteDimensional K W] (D : Untwisted W d.A)
    (a b t : K) (ht : t ≠ d.bad a b) :
    let r := (a,b,t)
    finrank K (ker (D.projectedJets r)) = 4 ∧ finrank K (ker (projected d.A r)) = 2 ∧
    Function.Surjective (D.ev.domRestrict (ker (D.projectedJets r))) ∧
    Function.Bijective (d.ev r) ∧ FreeDirections F.E Q (ker (projected d.A r)) := by
  have g := (d.sharp a b t).mpr ht
  exact ⟨D.dim_kernel _,twisted_rank _ _,D.evaluate _,g,F.free ((d.isomorphism _).mp g)⟩

end
end EPI.MovingZero
