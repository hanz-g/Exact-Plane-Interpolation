import EPIActualNativeRegularIdealSiteTensorProductIso
import EPIActualNativeGlobalRegularPrincipalIdealIso
import EPIActualNativeSiteTensorTrivialFactors

/-! Native powers of regular ideal modules in the literal named site tensor.
This uses only the checked regular-principal product comparison. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealProductSameInsertion
open EPI.ActualNativeGlobalRegularPrincipalIdealIso
open EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem regular_principal_atlas_pow {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (n : ℕ) : RegularPrincipalAroundEveryPoint (I^n) := by
  intro x
  obtain ⟨A,hA,a,ha,h⟩ := hI x
  have hReg : IsSMulRegular Γ(X,A.val) a := ha.left
  have haReg : IsRegular (a ^ n) :=
    (Commute.isRegular_iff (fun r => mul_comm (a ^ n) r)).mpr (hReg.pow n)
  refine ⟨A,hA,a^n,haReg,?_⟩
  change (I.ideal A)^n = Ideal.span (Set.singleton (a^n))
  rw [h]
  exact Ideal.span_singleton_pow a n

private theorem unit_to_ideal_zero_power {X : Scheme.{u}} (I : X.IdealSheafData) :
    Nonempty (O X ≅ (I^0).sheaf) := by
  obtain ⟨e,_⟩ := exists_actual_native_regular_global_principal_ideal_iso (I^0) (1 : Γ(X,⊤))
    (fun V => by rw [map_one]; exact isRegular_one)
    (fun A => by
      change (I.ideal A)^0 = _
      rw [pow_zero, map_one, Ideal.one_eq_top]
      exact (Ideal.span_singleton_one (α := Γ(X,A.val))).symm)
  exact ⟨e⟩

theorem actual_native_regular_ideal_tensor_power_iso
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : RegularPrincipalAroundEveryPoint I) (n : ℕ) :
    Nonempty (nativeSiteTensorPower X I.sheaf n ≅ (I^n).sheaf) := by
  induction n with
  | zero => exact unit_to_ideal_zero_power I
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨m,_⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso (I^n) I
      (regular_principal_atlas_pow I hI n) hI
    exact ⟨TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := I.sheaf) e ≪≫ m ≪≫
      eqToIso (congrArg (fun J : X.IdealSheafData => J.sheaf) (pow_succ I n).symm)⟩

end EPI.ActualNativeRegularIdealTensorPower
