import EPIActualIdealRegularAffineFrame
import EPICobleCubicSquareFrameFromIdealReadback

/-! Affine refinement of the actual square fraction. The denominator
unit is obtained on its genuine basic open, not imposed on the whole
ambient affine. All generators and equations restrict via the same
structure sheaf map. -/
noncomputable section
namespace EPI.ActualAffineSquareFractionRefinement
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}

abbrev restrictRing {U V : X.affineOpens} (h : V.val ≤ U.val) :
    Γ(X,U.val) →+* Γ(X,V.val) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem actual_regular_restrict_affine {U V : X.affineOpens} (h : V.val ≤ U.val)
    {a : Γ(X,U.val)} (ha : IsRegular a) : IsRegular (restrictRing h a) := by
  let f : X ⟶ X := 𝟙 X
  have e : V.val ≤ f ⁻¹ᵁ U.val := h
  let q := f.appLE U.val V.val e
  let _ := q.hom.toAlgebra
  have : Module.Flat Γ(X,U.val) Γ(X,V.val) := f.flat_appLE U.property V.property e
  have hq : q a = restrictRing h a := rfl
  have hLeft : IsSMulRegular Γ(X,U.val) a := ha.left
  have hSmallSMul : IsSMulRegular Γ(X,V.val) (restrictRing h a) := by
    rw [← hq]
    simpa only [RingHom.algebraMap_toAlgebra] using hLeft.of_flat (S := Γ(X,V.val))
  have hSmall : IsLeftRegular (restrictRing h a) := isLeftRegular_iff.mpr hSmallSMul
  exact ⟨hSmall,hSmall.right_of_commute (fun z => mul_comm _ z)⟩

theorem actual_affine_ideal_restrict_span {U V : X.affineOpens} (h : V.val ≤ U.val)
    (D : X.IdealSheafData) (a : Γ(X,U.val))
    (hD : D.ideal U = Ideal.span (Set.singleton a)) :
    D.ideal V = Ideal.span (Set.singleton (restrictRing h a)) := by
  calc
    _ = (D.ideal U).map (restrictRing h) := (D.map_ideal h).symm
    _ = (Ideal.span (Set.singleton a)).map (restrictRing h) := congrArg _ hD
    _ = _ := by
      rw [Ideal.map_span]
      exact congrArg (fun s : Set Γ(X,V.val) => Ideal.span s)
        (Set.image_singleton (f := fun y : Γ(X,U.val) => restrictRing h y) (a := a))

abbrev denominatorAffineOpen (U : X.affineOpens) (d : Γ(X,U.val)) : X.affineOpens :=
  ⟨X.basicOpen d,U.property.basicOpen d⟩

theorem actual_unit_on_affine_below_denominator {U V : X.affineOpens} (d : Γ(X,U.val))
    (h : V.val ≤ X.basicOpen d) :
    IsUnit (restrictRing (h.trans (X.basicOpen_le d)) d) := by
  let B := denominatorAffineOpen U d
  let hB : B.val ≤ U.val := X.basicOpen_le d
  have hu : IsUnit (restrictRing hB d) := X.toRingedSpace.isUnit_res_basicOpen d
  have he : restrictRing (h.trans hB) d = restrictRing (U := B) (V := V) h
      (restrictRing hB d) := by
    have ec : (homOfLE (h.trans hB) : V.val ⟶ U.val) =
        (homOfLE h : V.val ⟶ B.val) ≫ (homOfLE hB : B.val ⟶ U.val) := Subsingleton.elim _ _
    change X.presheaf.map (homOfLE (h.trans hB)).op d =
      X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE hB).op d)
    rw [ec,op_comp,Functor.map_comp]
    rfl
  exact he.symm ▸ hu.map (restrictRing (U := B) (V := V) h)

theorem actual_cubic_square_fraction_on_affines_below_denominator
    {U V : X.affineOpens} (D : X.IdealSheafData) (F C e d g : Γ(X,U.val))
    (hC : C = e*d)
    (hF : Ideal.span (Set.singleton F) = Ideal.span (Set.singleton (e^2*g)))
    (hD : D.ideal U = Ideal.span (Set.singleton g))
    (he : IsRegular e) (hg : IsRegular g) (h : V.val ≤ X.basicOpen d) :
    let q := restrictRing (h.trans (X.basicOpen_le d))
    ∃! w : Γ(X,V.val), (q C)^2*w = q F ∧ IsRegular w ∧
      D.ideal V = Ideal.span (Set.singleton w) := by
  let hVU : V.val ≤ U.val := h.trans (X.basicOpen_le d)
  let q := restrictRing hVU
  have hCq : q C = q e*q d := (congrArg q hC).trans (map_mul q e d)
  have hm (r : Γ(X,U.val)) : (Ideal.span (Set.singleton r)).map q =
      Ideal.span (Set.singleton (q r)) := by
    rw [Ideal.map_span]
    exact congrArg (fun s : Set Γ(X,V.val) => Ideal.span s)
      (Set.image_singleton (f := fun y : Γ(X,U.val) => q y) (a := r))
  have hFq : Ideal.span (Set.singleton (q F)) = Ideal.span (Set.singleton ((q e)^2*q g)) := by
    have hEq : q (e^2*g) = (q e)^2*q g :=
      (map_mul q _ _).trans (congrArg (fun z : Γ(X,V.val) => z*q g) (map_pow q e 2))
    exact (hm F).symm.trans ((congrArg (Ideal.map q) hF).trans
      ((hm (e^2*g)).trans (congrArg (fun z : Γ(X,V.val) => Ideal.span (Set.singleton z)) hEq)))
  have heq := actual_regular_restrict_affine hVU he
  have hgq := actual_regular_restrict_affine hVU hg
  have hdq := actual_unit_on_affine_below_denominator d h
  have hDq := actual_affine_ideal_restrict_span hVU D g hD
  obtain ⟨b,hb⟩ := Ideal.span_singleton_le_span_singleton.mp hFq.ge
  have hProductRegular : IsRegular ((q e)^2*q g) := (heq.pow 2).mul hgq
  have hFactorRegular : IsRegular (q F*b) := hb ▸ hProductRegular
  have hfq : IsRegular (q F) := hFactorRegular.of_mul_left
  obtain ⟨w,hw,hu⟩ := EPI.CobleCubicSquareRegularFrame.cubic_square_unique_frame_of_total_ideal_readback
    (q F) (q C) (q e) (q d) (q g) hCq hFq heq hdq
  refine ⟨w,⟨hw.1,IsRegular.of_mul_right (hw.1.symm ▸ hfq),hDq.trans hw.2.symm⟩,?_⟩
  intro z hz
  exact hu z ⟨hz.1,hz.2.2.symm.trans hDq⟩

end EPI.ActualAffineSquareFractionRefinement
