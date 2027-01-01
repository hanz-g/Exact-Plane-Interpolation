import BiranIIOriginalNativePrunedMarkedLift

/-! Native ratio-map readback at the actual same pruned mark, before taking the closed fiber. -/
namespace BiranII.OriginalNativePrunedMarkedRatioComposite
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedMarkedLift
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R]
variable (J : Ideal (Polynomial A)) (g : Polynomial A →+* R)
variable (hJ : J.map g = Ideal.span ({g Polynomial.X} : Set R))
variable (hreg : IsLeftRegular (g Polynomial.X))
variable (d : A) (hu : IsUnit (g (Polynomial.C d)))
variable (coord : AxisPolynomial k →ₐ[k] A)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)

local notation "T" => (Polynomial.X : Polynomial A)
local notation "mark" => (nativePrunedMarkedLift J g hJ hreg d hu)
local notation "ratio" => (nativeTensorRatioCoeff J d coord ha)

private theorem markedRatioParameter :
    RingHom.comp (RingHom.comp mark ratio) MvPolynomial.C = g.comp (Polynomial.mapRingHom (algebraMap k A)) := by
  apply Polynomial.ringHom_ext
  · intro c
    change mark (ratio (MvPolynomial.C (Polynomial.C c))) =
      g (Polynomial.map (algebraMap k A) (Polynomial.C c))
    have hc : ratio (MvPolynomial.C (Polynomial.C c)) =
        nativePrunedOldCoeff J d (algebraMap k A c) :=
      (MvPolynomial.eval₂Hom_C _ _ _).trans (Polynomial.eval₂_C _ _)
    rw [hc, Polynomial.map_C]
    exact native_pruned_marked_lift_coeff J g hJ hreg d hu (Polynomial.C (algebraMap k A c))
  · change mark (ratio (MvPolynomial.C (Polynomial.X : Polynomial k))) =
      g (Polynomial.map (algebraMap k A) (Polynomial.X : Polynomial k))
    rw [native_tensor_ratio_coeff_parameter, Polynomial.map_X]
    exact native_pruned_marked_lift_coeff J g hJ hreg d hu T

private theorem markedRatioAxis (a : Fin 2) (q : R)
    (hq : g (Polynomial.C (coord (MvPolynomial.X a))) = g T * q) :
    mark (ratio (MvPolynomial.X a)) = q := by
  let p : NativeMarkPruned J d := nativePrunedRatio J d coord a (ha a)
  let c : Polynomial A →+* NativeMarkPruned J d :=
    (algebraMap (NativeMarkAffine J) (NativeMarkPruned J d)).comp
      (algebraMap (Polynomial A) (NativeMarkAffine J))
  let F : NativeMarkPruned J d →+* R := mark
  have hc (b : Polynomial A) : F (c b) = g b :=
    native_pruned_marked_lift_coeff J g hJ hreg d hu b
  have hp : c T * p = c (Polynomial.C (coord (MvPolynomial.X a))) :=
    native_pruned_ratio_product J d coord a (ha a)
  have hprod : g T * F p = g T * q := by
    calc
      g T * F p = F (c T) * F p := congrArg (fun x : R => x * F p) (hc T).symm
      _ = F (c T * p) := (map_mul F (c T) p).symm
      _ = F (c (Polynomial.C (coord (MvPolynomial.X a)))) := congrArg F hp
      _ = g (Polynomial.C (coord (MvPolynomial.X a))) := hc _
      _ = g T * q := hq
  exact (congrArg F (native_tensor_ratio_coeff_X J d coord ha a)).trans (hreg hprod)

theorem actual_original_native_pruned_mark_ratio_composite
    [Algebra k R] (t : R) (axes : Fin 2 → R)
    (hParam : g.comp (Polynomial.mapRingHom (algebraMap k A)) =
      Polynomial.eval₂RingHom (algebraMap k R) t)
    (hAxes : ∀ a, g (Polynomial.C (coord (MvPolynomial.X a))) = g T * axes a) :
    RingHom.comp mark ratio = (MvPolynomial.eval axes).comp
      (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change mark (ratio (MvPolynomial.C c)) = MvPolynomial.eval axes
      (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t) (MvPolynomial.C c))
    rw [MvPolynomial.map_C, MvPolynomial.eval_C]
    exact (RingHom.congr_fun (markedRatioParameter J g hJ hreg d hu coord ha) c).trans
      (RingHom.congr_fun hParam c)
  · intro a
    change mark (ratio (MvPolynomial.X a)) = MvPolynomial.eval axes
      (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t) (MvPolynomial.X a))
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
    exact markedRatioAxis J g hJ hreg d hu coord ha a (axes a) (hAxes a)

end
end BiranII.OriginalNativePrunedMarkedRatioComposite
