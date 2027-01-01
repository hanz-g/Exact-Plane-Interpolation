import BiranIINativeRuledUpperAdjointCoordinates

/-! Lemma 10.4 uses integral section coefficient and integral mark
orders, with only the fibre coordinate real at its endpoints. Use
the strictly checked integral adjoint and realification identities
at fibre coordinate zero, then the literal fibre translation. -/
namespace BiranII.NativeRuledPrintedRealAdjoint
open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledRealIntersection
open BiranII.NativeRuledUpperAdjointCoordinates
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

private theorem fibre_translate
    {X : Scheme.{u}} {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (a b y : ℝ) (v : Fin r → ℝ) :
    nativeRuledRealClass S F E a (y+b) v =
      nativeRuledRealClass S F E a b v + (y ⊗ₜ[ℤ] Additive.ofMul F) := by
  unfold nativeRuledRealClass
  rw [TensorProduct.add_tmul]
  ac_rfl

theorem actual_native_ruled_printed_real_adjoint
    {X : Scheme.{u}} {r : ℕ} (h : ℕ)
    (S F : LineBundleClass X) (E : Fin r → LineBundleClass X)
    (x : ℕ) (w : Fin r → ℕ) (y : ℝ) :
    nativeRuledRealClass S F E (x:ℝ) y (fun i => (w i:ℝ)) -
      (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (nativeRuledCanonicalCoordinateClass h S F E) =
      nativeRuledRealClass S F E ((x:ℝ)+2) (y+(h:ℝ)+2) (fun i => (w i:ℝ)+1) := by
  let D : LineBundleClass X := nativeRuledTotalMarkedClass S F E (x:ℤ) 0 w
  let C : LineBundleClass X :=
    nativeRuledTotalMarkedClass S F E ((x:ℤ)+2) ((h:ℤ)+2) (fun i => w i+1)
  let K : LineBundleClass X := nativeRuledCanonicalCoordinateClass h S F E
  let V : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul K
  let U := nativeRuledRealClass S F E (x:ℝ) 0 (fun i => (w i:ℝ))
  let U' := nativeRuledRealClass S F E ((x:ℝ)+2) ((h:ℝ)+2) (fun i => (w i:ℝ)+1)
  have hD : U = (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul D := by
    simpa only [U,D,Int.cast_natCast,Int.cast_zero] using
      actual_native_ruled_realification S F E (x:ℤ) 0 w
  have hC : U' = (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul C := by
    simpa only [U',C,Int.cast_natCast,Int.cast_add,Int.cast_ofNat,Nat.cast_add,Nat.cast_one] using
      actual_native_ruled_realification S F E ((x:ℤ)+2) ((h:ℤ)+2) (fun i => w i+1)
  have hDC : D*K⁻¹ = C := by
    simpa only [D,C,K,zero_add] using
      actual_native_ruled_adjoint_coordinate_class h S F E (x:ℤ) 0 w
  have hZero : U-V=U' := by
    rw [hD,hC,←hDC]
    change (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul D - (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul K =
      (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (D*K⁻¹)
    rw [ofMul_mul,ofMul_inv,TensorProduct.tmul_add,TensorProduct.tmul_neg,sub_eq_add_neg]
  let t : ℝ ⊗[ℤ] Additive (LineBundleClass X) := y ⊗ₜ[ℤ] Additive.ofMul F
  have hy : nativeRuledRealClass S F E (x:ℝ) y (fun i => (w i:ℝ)) = U+t := by
    simpa only [U,t,add_zero] using fibre_translate S F E (x:ℝ) 0 y (fun i => (w i:ℝ))
  have hy' : nativeRuledRealClass S F E ((x:ℝ)+2) (y+(h:ℝ)+2)
      (fun i => (w i:ℝ)+1) = U'+t := by
    simpa only [U',t,add_assoc] using
      fibre_translate S F E ((x:ℝ)+2) ((h:ℝ)+2) y (fun i => (w i:ℝ)+1)
  change nativeRuledRealClass S F E (x:ℝ) y (fun i => (w i:ℝ)) - V =
    nativeRuledRealClass S F E ((x:ℝ)+2) (y+(h:ℝ)+2) (fun i => (w i:ℝ)+1)
  rw [hy,hy',←hZero,sub_eq_add_neg,sub_eq_add_neg]
  ac_rfl

end
end BiranII.NativeRuledPrintedRealAdjoint
