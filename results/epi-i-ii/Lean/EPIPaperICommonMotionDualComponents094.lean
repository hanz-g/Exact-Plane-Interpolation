import EPIPaperICommonMotionDualExact094

/-! I 2.6. Additivity after pullback and dualization. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent EPI.Incidence.NormalDirections.Nested
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}} {A B C : X.Modules}

section
/-! Paper I, Proposition 2.6. The dual of a pulled-back finite direct sum. -/
@[simp] theorem transpose_id : transposeMap (𝟙 A) = 𝟙 _ := by
  simp [transposeMap]

theorem transpose_comp (f : A ⟶ B) (g : B ⟶ C) :
    transposeMap (f ≫ g) = transposeMap g ≫ transposeMap f := by
  simp [transposeMap]

theorem transpose_sum {ι : Type*} [Fintype ι] (f : ι → (A ⟶ B)) :
    transposeMap (∑ i, f i) = ∑ i, transposeMap (f i) := by
  apply uncurry_injective
  have d (g : A ⟶ B) : uncurry (transposeMap g) = g ▷ functional B ≫ NormalDirections.Tangent.evaluate B :=
    pre_evaluate g
  rw [d]
  simp only [uncurry_eq,NormalDirections.Tangent.evaluate, sum_whiskerRight,
    whiskerLeft_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (d _).symm

theorem pulled_dual_total (π : Y ⟶ X) {ι : Type*} [Fintype ι]
    (F : ι → X.Modules) [HasBiproduct F] :
    (∑ i, transposeMap ((Scheme.Modules.pullback π).map (biproduct.ι F i)) ≫
        transposeMap ((Scheme.Modules.pullback π).map (biproduct.π F i))) =
      𝟙 (functional ((Scheme.Modules.pullback π).obj (⨁ F))) := by
  simp only [← transpose_comp,← Functor.map_comp,← transpose_sum,
    ← Functor.map_sum,biproduct.total]
  exact (congrArg transposeMap ((Scheme.Modules.pullback π).map_id (⨁ F))).trans transpose_id
end

section
/-! Paper I, Proposition 2.6. Cohomology of duals of finite sums after any pullback. -/
variable (K : Type u) [Field K] [yK : Y.Over (Spec (.of K))] (π : Y ⟶ X)
include yK

theorem sum_dual_vanish {ι : Type*} [Fintype ι] (F : ι → X.Modules) [HasBiproduct F]
    (d : ℕ) (z : ∀ i, Subsingleton (Cohomology (functional ((Scheme.Modules.pullback π).obj (F i))) d)) :
    Subsingleton (Cohomology (functional ((Scheme.Modules.pullback π).obj (⨁ F))) d) := by
  let G := Scheme.Modules.pullback π
  let M := functional (G.obj (⨁ F))
  let a (i : ι) := transposeMap (G.map (biproduct.ι F i))
  let b (i : ι) := transposeMap (G.map (biproduct.π F i))
  have h : (∑ i, (cohomologyMapBaseLinear K Y (b i) d).comp
      (cohomologyMapBaseLinear K Y (a i) d)) = LinearMap.id := by
    calc
      _ = ∑ i, cohomologyMapBaseLinear K Y (a i ≫ b i) d :=
        Finset.sum_congr rfl fun i _ => (cohomologyMapBaseLinear_comp K Y (a i) (b i) d).symm
      _ = cohomologyMapBaseLinear K Y (∑ i, a i ≫ b i) d :=
        (cohomologyMapBaseLinear_sum K Y Finset.univ (fun i => a i ≫ b i) d).symm
      _ = cohomologyMapBaseLinear K Y (𝟙 M) d :=
        congrArg (fun f => cohomologyMapBaseLinear K Y f d) (pulled_dual_total π F)
      _ = _ := cohomologyMapBaseLinear_id K Y M d
  refine ⟨fun x y => ?_⟩
  rw [← LinearMap.id_apply (R:=K) x,← LinearMap.id_apply (R:=K) y,← h,
    LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (cohomologyMapBaseLinear K Y (b i) d) ((z i).elim _ _)
end

end
end EPI.Incidence.PlaneMotion
