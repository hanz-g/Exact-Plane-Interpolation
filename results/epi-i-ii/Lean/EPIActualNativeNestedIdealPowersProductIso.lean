import EPIActualNativeDoubleProductImage
import EPIActualNativeRegularIdealTensorPower

/-! Multiplying the same regular ideal powers inside an actual
cofinally framed module gives the actual sum of the powers, via the
same included native submodule. No abstract associator needed. -/
noncomputable section
namespace EPI.ActualNativeDoubleProductImage
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.ActualOpenDualFrame EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem exists_native_nested_ideal_powers_same_insertion
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)
    (hI : RegularPrincipalAroundEveryPoint I) (hM : HasNativeCofinalFrames M)
    (m t : ℕ) :
    ∃ e : product (I^t) (product (I^m) M) ≅ product (I^(m+t)) M,
      e.hom ≫ productι (I^(m+t)) M = doubleProductι (I^m) (I^t) M := by
  refine native_double_product_iso_of_cofinal_common_image (I^m) (I^t) (productι (I^(m+t)) M) ?_
  intro T x
  obtain ⟨A,hA,a₀,ha₀,hIA⟩ := hI x.val
  obtain ⟨Q,hQ,hxQ,⟨eQ⟩⟩ := hM (T ⊓ A.val) x.val ⟨x.property,hA⟩
  obtain ⟨U,hUA,hxU,hUQ⟩ := exists_isAffineOpen_mem_and_subset hxQ
  let U' : X.affineOpens := ⟨U,hUA⟩
  let hUA' : U'.val ≤ A.val := hUQ.trans (hQ.trans inf_le_right)
  let r := X.presheaf.map (homOfLE hUA').op
  let a : Γ(X,U'.val) := r a₀
  have hP : I.ideal U' = Ideal.span (Set.singleton a) :=
    (I.map_ideal hUA').symm.trans
      ((congrArg (Ideal.map r.hom) hIA).trans
        ((Ideal.map_span r.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  obtain ⟨c,hc,hcI⟩ := regularPrincipal_affine_shrink I A U' hUA' a₀ ha₀.left hIA
  have ha : IsRegular a := regular_of_regular_mem_principal hc
    ((congrArg (fun J : Ideal Γ(X,U'.val) => c ∈ J) hP).mp hcI)
  let e := restrictNativeFrame M (homOfLE hUQ) eQ
  have hPow (n : ℕ) : (I^n).ideal U' = Ideal.span (Set.singleton (a^n)) := by
    change (I.ideal U')^n = _
    rw [hP]
    exact Ideal.span_singleton_pow a n
  have hReg (n : ℕ) : IsRegular (a^n) :=
    (Commute.isRegular_iff (fun x => mul_comm (a^n) x)).mpr (ha.left.pow n)
  have hSpan : (I^(m+t)).ideal U' = Ideal.span (Set.singleton (a^m*a^t)) :=
    (hPow (m+t)).trans (congrArg (fun b : Γ(X,U'.val) => Ideal.span (Set.singleton b)) (pow_add a m t))
  have hMul : (I^m*I^t).ideal U' = Ideal.span (Set.singleton (a^m*a^t)) :=
    (congrArg (fun H : X.IdealSheafData => H.ideal U') (pow_add I m t).symm).trans hSpan
  obtain ⟨eN,heN⟩ := actual_regular_product_has_native_coefficient (I^(m+t)) M U'
    (a^m*a^t) ((hReg m).mul (hReg t)) hSpan e
  exact ⟨U',hUQ.trans (hQ.trans inf_le_left),hxU,a^m,a^t,a^m*a^t,e,eN,
    hReg m,hReg t,hPow m,hPow t,hMul,heN⟩

end EPI.ActualNativeDoubleProductImage
