import EPIPaperISexticOriginalSourceCoefficientGlobal

/-! Actual rational fractions on the original binary Proj extend over the
genuine basic open on which their denominator is invertible. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProj_fraction_section_on_basicOpen (U : (P K).Opens)
    (p q : Γ(P K, U)) (x : P K) (hx : x ∈ (P K).basicOpen q) :
    ∃ (hW : genericPoint (P K) ∈ (P K).basicOpen q) (hU : genericPoint (P K) ∈ U)
      (b : Γ(P K, (P K).basicOpen q)),
      (P K).presheaf.germ ((P K).basicOpen q) (genericPoint (P K)) hW b =
        (P K).presheaf.germ U (genericPoint (P K)) hU p /
        (P K).presheaf.germ U (genericPoint (P K)) hU q := by
  let X := P K
  let W : X.Opens := X.basicOpen q
  let hWU : W ≤ U := X.basicOpen_le q
  let y := genericPoint X
  let hyW : y ∈ W := ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
    ⟨x, ⟨Set.mem_univ x, hx⟩⟩
  let hyU : y ∈ U := hWU hyW
  let m : W ⟶ U := homOfLE hWU
  let r := X.presheaf.map m.op
  let a := X.presheaf.germ U y hyU
  let w := X.presheaf.germ W y hyW
  have hres (v : Γ(X, U)) : w (r v) = a v :=
    TopCat.Presheaf.germ_res_apply X.presheaf m y hyW v
  have hu : IsUnit (r q) := X.toRingedSpace.isUnit_res_basicOpen q
  let u : (Γ(X, W))ˣ := hu.unit
  let b : Γ(X, W) := r p * ↑(u⁻¹)
  have hunit : (↑(u⁻¹) : Γ(X, W)) * r q = 1 :=
    (congrArg (fun v : Γ(X, W) => (↑(u⁻¹) : Γ(X, W)) * v) hu.unit_spec).symm.trans u.inv_val
  have hmul : b * r q = r p :=
    (mul_assoc _ _ _).trans ((congrArg (fun v => r p * v) hunit).trans (mul_one _))
  have hq : w (r q) ≠ 0 := (hu.map w.hom).ne_zero
  have hq' : a q ≠ 0 := fun he => hq ((hres q).trans he)
  refine ⟨hyW, hyU, b, (eq_div_iff hq').2 ?_⟩
  calc
    w b * a q = w b * w (r q) := congrArg (fun v => w b * v) (hres q).symm
    _ = w (b * r q) := (map_mul w.hom _ _).symm
    _ = w (r p) := congrArg (fun v : Γ(X, W) => w v) hmul
    _ = a p := hres p

end EPIPaperISexticProj
