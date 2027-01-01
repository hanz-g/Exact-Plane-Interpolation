import EPIPaperIBridgeComparisonProjectionThroughOld

/-! The same quotient remains a cokernel on every further base, even along the seam -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {S X C : Scheme.{u}} (k : S ⟶ X) (J : X.IdealSheafData)
variable [IsClosedImmersion k] (h : k.ker ≤ J)
local notation "K₁" => (Scheme.Modules.pullback k)
variable (i : C ⟶ S)
local notation "P" => Scheme.Modules.pullback i

omit [IsClosedImmersion k] in
theorem factor_after {A B D : S.Modules} (a : A ⟶ B) (p : B ⟶ D)
    (fac : ∀ (N : S.Modules) (w : B ⟶ N), a ≫ w = 0 → ∃ f : D ⟶ N, p ≫ f = w)
    {L : C.Modules} (w : (P).obj B ⟶ L) (z : (P).map a ≫ w = 0) :
    ∃ f : (P).obj D ⟶ L, (P).map p ≫ f = w := by
  let d := pullbackPushforwardAdjunction i
  have hz : a ≫ d.homEquiv _ _ w = 0 := by
    rw [← d.homEquiv_naturality_left,z]
    exact transpose_zero i
  obtain ⟨f,hf⟩ := fac _ _ hz
  exact ⟨(d.homEquiv _ _).symm f,(d.homEquiv _ _).injective (by
    rw [d.homEquiv_naturality_left,Equiv.apply_symm_apply,hf])⟩

theorem seam_factor {L : C.Modules} (w : ((Scheme.Modules.pullback (i ≫ k)).obj J.sheaf) ⟶ L)
    (z : (Scheme.Modules.pullback (i ≫ k)).map (k.ker.sheafHomOfLE h) ≫ w = 0) :
    ∃ f : (P).obj (J.comap k).sheaf ⟶ L,
      (P).map (J.pullbackSheafHom k) ≫ f = (pullbackComp i k).hom.app J.sheaf ≫ w := by
  refine factor_after i ((K₁).map (k.ker.sheafHomOfLE h)) (J.pullbackSheafHom k)
    (fun _ w z => old_factor k J h w z) _ ?_
  have p := (pullbackComp i k).hom.naturality (k.ker.sheafHomOfLE h)
  rw [← Category.assoc]
  exact (congrArg (· ≫ w) p).trans (by rw [Category.assoc,z,comp_zero])

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
