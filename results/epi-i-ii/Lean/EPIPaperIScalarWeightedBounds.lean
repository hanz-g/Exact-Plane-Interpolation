import EPIPaperIScalarSystem

/-! The geometric section space injects into the kernel on scalar sections. This direction never needs surjectivity of the elementary modification at the level of global sections. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}

variable [V.IsQuasicoherent] (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra
variable (t : Branch.AtTrace (K:=K) I K) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ B.domain)
    (d : I.IsEffectiveCartier)
    (p : LineFrame d.toInvertibleSheaf.dual.obj B.domain)
    (f : V ⟶ d.toInvertibleSheaf.dual.obj)
    (w : j ≫ f = (ExtRow.pointRow d).i)

open EPI.Elliptic EPI.Elliptic.Scalar LinearMap Module
variable [IsIntegral X] [QuasiSeparatedSpace X] {u r : ℕ → ℕ}


include h w in
theorem lower_vanish (k : Monotone u)
    (a : Function.Injective (system t B b d p f m r)) (v : ∀ i ≤ m, r i ≤ u i) :
    sections K j q I u m L.obj = ⊥ := by
  apply eq_bot_iff.mpr
  intro x l
  apply (Submodule.mem_bot _).mpr
  apply projected_mono h t B b d p f w m
  rw [map_zero]
  apply jets_injective a v
  rw [map_zero]
  exact mem_ker.mp (system_mem h t B b d p f w k ⟨x,l⟩)

include h w in
theorem upper_bound (k : Monotone u)
    (a : Function.Bijective (system t B b d p f m r)) (v : ∀ i ≤ m, u i ≤ r i) :
    (finrank K (sections K j q I u m L.obj) : ℤ) ≤
      amount m (lengths m r) - amount m (lengths m u) := by
  let H := sections K j q I u m L.obj
  let F := system t B b d p f m u
  let A : H →ₗ[K] ker F :=
    ((projections h f K m L).comp H.subtype).codRestrict _ (system_mem h t B b d p f w k)
  have e : Function.Injective A := fun x y l => Subtype.ext
    (projected_mono h t B b d p f w m (congrArg Subtype.val l))
  have := Module.Finite.of_injective _ a.1
  rw [← jets_kernel a v]
  exact Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective e)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
