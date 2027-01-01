import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Comparison
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-! Dense twisted comparison for the actual Chow modification.
A single positive-degree homogeneous element avoids all generic
points, not just one component. Arbitrarily high powers preserve
the actual nonvanishing open, so this works also over finite fields
and for reducible/nonreduced proper schemes. -/
namespace BiranII.NativeDenseHomogeneousTwistedComparison
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R W : Type u} [CommRing R] [AddCommMonoid W] [Module R W]
variable {X Y : Scheme.{u}}
local notation "𝒜" => homogeneousSubmodule R W

def nativeHomogeneousPowerSection (i : X ⟶ Proj 𝒜)
    {m : ℕ} (a : 𝒜 m) (d : ℕ) :
    Γ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 ((m * d : ℕ) : ℤ)),⊤) :=
  i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
    (Proj.toTwistingSheaf 𝒜 rfl ⊤
      ⟨(a : _root_.SymmetricAlgebra R W)^d,
        by simpa [Nat.mul_comm] using SetLike.pow_mem_graded d a.property⟩)

theorem actual_native_homogeneous_power_nonvanishing
    (i : X ⟶ Proj 𝒜) {m : ℕ} (a : 𝒜 m) (d : ℕ) :
    i ⁻¹ᵁ Proj.basicOpen 𝒜 (a : _root_.SymmetricAlgebra R W) ≤
      ((Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf 𝒜 ((m*d : ℕ) : ℤ))).nonvanishingLocus
          (nativeHomogeneousPowerSection i a d) := by
  unfold nativeHomogeneousPowerSection
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq,
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι R W)
      (ι_mem_homogeneousSubmodule R W) (iSup_basicOpen_ι_eq_top R W id (by simp))]
  exact i.preimage_mono (Proj.le_basicOpen_pow 𝒜 _ d)

def nativeHomogeneousTwistedComparison (π : X ⟶ Y) (i : X ⟶ Proj 𝒜)
    (M : Y.Modules) {m : ℕ} (a : 𝒜 m) (d : ℕ) :
    M ⟶ (Scheme.Modules.pushforward π).obj
      ((Scheme.Modules.pullback π).obj M ⊗ (Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf 𝒜 ((m*d : ℕ) : ℤ))) :=
  (pullbackPushforwardAdjunction π).unit.app M ≫
    (Scheme.Modules.pushforward π).map
      (tensorWithSection ((Scheme.Modules.pullback π).obj M)
        (nativeHomogeneousPowerSection i a d))

/-- Over a dense open of the same modified scheme, the actual
adjunction followed by tensoring with any power of one homogeneous
section is invertible. -/
theorem actual_native_dense_homogeneous_twisted_comparison
    (π : X ⟶ Y) [TauCeti.AlgebraicGeometry.IsModification π] [Surjective π] [NoetherianSpace X]
    (i : X ⟶ Proj 𝒜) (M : Y.Modules) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (a : 𝒜 m) (V : Y.Opens),
      Dense (V : Set Y) ∧
      ∀ d : ℕ, IsIso ((restrictFunctor V.ι).map
        (nativeHomogeneousTwistedComparison π i M a d)) := by
  obtain ⟨U,hU,hUpre,hIso⟩ := TauCeti.AlgebraicGeometry.IsModification.exists_isIso_morphismRestrict (f := π)
  let _ : IsIso (π ∣_ U) := hIso
  obtain ⟨m,hm,a,ha,hgen,-⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    ((genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).image i)
    (W := ⊤) (fun _ _ => Opens.mem_top _)
  let D := i ⁻¹ᵁ Proj.basicOpen 𝒜 a
  have hD : Dense (D : Set X) :=
    (dense_iff_closure_eq.mpr genericPoints.closure).mono fun x hx =>
      hgen ⟨x,hx,rfl⟩
  obtain ⟨V,hVU,hV⟩ := π.exists_le_and_preimage_eq_inf_of_isIso_morphismRestrict U D
  have hVD : π ⁻¹ᵁ V ≤ D := hV.le.trans inf_le_right
  have hDense : Dense (π ⁻¹ᵁ V : Set X) := by
    rw [hV,Opens.coe_inf]
    exact hUpre.inter_of_isOpen_right hD D.isOpen
  have hVDense : Dense (V : Set Y) := by
    refine dense_iff_inter_open.mpr fun S hS hSne => ?_
    obtain ⟨y,hy⟩ := hSne
    obtain ⟨x,hx⟩ := π.surjective y
    obtain ⟨z,hzS,hzV⟩ := hDense.inter_open_nonempty (π ⁻¹' S)
      (hS.preimage π.continuous) ⟨x,by simpa only [Set.mem_preimage,hx] using hy⟩
    exact ⟨π z,hzS,(Scheme.Hom.mem_preimage π).mp hzV⟩
  refine ⟨m,hm,⟨a,ha⟩,V,hVDense,fun d => ?_⟩
  refine isIso_restrictFunctor_map_of_isIso_app _ V fun T hT => ?_
  have := isIso_unit_app_app_of_isIso_morphismRestrict π M (hT.trans hVU)
  rw [nativeHomogeneousTwistedComparison,Scheme.Modules.Hom.comp_app,pushforward_map_app,
    ConcreteCategory.isIso_iff_bijective]
  exact (bijective_tensorWithSection_app _ _
    ((π.preimage_mono hT).trans
      (hVD.trans (actual_native_homogeneous_power_nonvanishing i ⟨a,ha⟩ d)))).comp
      (ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction π).unit.app M).app T))

end
end BiranII.NativeDenseHomogeneousTwistedComparison
