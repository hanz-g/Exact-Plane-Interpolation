import EPIPaperIScalarChartTransition

/-! The elementary projections evaluated on the two adapted vectors have the required transition on the overlap. -/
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

variable {p : LineFrame P.obj C.domain} {p' : LineFrame P.obj A.domain}
    {d w a b : Γ(X,A.domain)} {f : A.domain ⟶ C.domain}
variable [V.IsQuasicoherent]


theorem Chart.coord_transition
    (r : shrink V f (C.pair true) = d • A.pair true + b • A.pair false)
    (t : C.twist.transition A.twist f a) (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    coords A.affine A.pair A.twist s =
      a • shift d b (baseMap f ∘ coords C.affine C.pair C.twist s) := by
  apply (localForm A.affine A.pair A.twist m).injective
  rw [← restrict_coordinates f C.affine A.affine C.twist A.twist C.pair A.pair
    a d b t (Chart.first_fixed f) r]
  simp only [coords,LinearEquiv.apply_symm_apply]
  have e : C.domain.leTop.op ≫ f.op = A.domain.leTop.op := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,e]

omit [V.IsQuasicoherent] in
theorem Chart.project_transition
    (r : shrink V f (C.pair true) = d • A.pair true + b • A.pair false)
    (v : p.transition p' f w) (g : V ⟶ P.obj) :
    p'.valueOf g (A.pair false) = w * baseMap f (p.valueOf g (C.pair false)) ∧
    d * p'.valueOf g (A.pair true) + b * p'.valueOf g (A.pair false) =
      w * baseMap f (p.valueOf g (C.pair true)) := by
  constructor
  · exact (congrArg (p'.valueOf g) (Chart.first_fixed (A:=A) (C:=C) f).symm).trans
      (v.read_map g _)
  exact (p'.valueOf_combine g (A.pair true) (A.pair false) d b).symm.trans
    ((congrArg (p'.valueOf g) r.symm).trans (v.read_map g _))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
