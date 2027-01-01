import EPIPaperIScalarDetectLast

/-! When the degree-one lines agree, the last line bounds the scalar nullity from below. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

variable {O : X.Opens} {V : X.Modules}
    {b : LineFrame T U} {b' : LineFrame T O} {e : LineFrame V U} {e' : LineFrame V O}
    {f : O ⟶ U} {a : Γ(X,O)}
variable (j : P.obj ≅ M.obj)


include j in
theorem LineAtlas.nullity [IsIntegral X] [QuasiSeparatedSpace X] {s : ℕ → ℤ} (w : Stair m s)
    [Module.Finite K Γ((scalarLine P M L m (Fin.last m).val).obj,⊤)]
    [Module.Finite K (LinearMap.ker (c.matrix m s))] :
    Module.finrank K Γ((scalarLine P M L m (Fin.last m).val).obj,⊤) ≤
      (s 0).toNat + Module.finrank K (LinearMap.ker (c.matrix m s)) := by
  let t := (c.aligned j).read (Fin.last m)
  let F : Γ((scalarLine P M L m (Fin.last m).val).obj,⊤) →ₗ[K] (Fin (s 0).toNat → K) :=
    LinearMap.pi fun i => (PowerSeries.coeff i.val).comp t
  let p : scalarSections P M L m →ₗ[K] Γ((scalarLine P M L m (Fin.last m).val).obj,⊤) :=
    LinearMap.proj (Fin.last m)
  have e : LinearMap.ker F ≤ (LinearMap.ker (c.matrix m s)).map p := by
    intro x h
    apply c.realize_last j w x
    rw [PowerSeries.X_pow_dvd_iff]
    intro a i
    exact congrFun (LinearMap.mem_ker.mp h) ⟨a,i⟩
  have u := Submodule.finrank_le (LinearMap.range F)
  rw [Module.finrank_pi,Fintype.card_fin] at u
  rw [← F.finrank_range_add_finrank_ker]
  exact Nat.add_le_add u ((Submodule.finrank_mono e).trans (Submodule.finrank_map_le _ _))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
