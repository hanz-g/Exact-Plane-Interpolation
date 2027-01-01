import EPIPaperIScalarTargets
import EPIPaperICommonSymmetricReadImage
import EPIPaperICommonSymmetricRefinement

/-! An auxiliary projection gives two coordinates in each adapted chart. Their restrictions account for the auxiliary transition. -/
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


def Chart.upper (C : Chart j q L.obj) : LineFrame M.obj C.domain := C.good.projects.choose

theorem Chart.upper_eq (C : Chart j q L.obj) :
    q.app C.domain (C.pair true) = C.upper.section₀ := C.good.projects.choose_spec

def LineFrame.valueOf (p : LineFrame W U) (g : V ⟶ W) (s : Γ(V,U)) :=
  p.synthesis.symm (g.app U s)

theorem LineFrame.valueOf_eq (p : LineFrame W U) (g : V ⟶ W) (s : Γ(V,U)) :
    g.app U s = (p.valueOf g s) • p.section₀ :=
  (p.synthesis.apply_symm_apply _).symm

theorem LineFrame.transition.read_map {p : LineFrame W U} {p' : LineFrame W O}
    {f : O ⟶ U} {a : Γ(X,O)} (h : p.transition p' f a)
    (g : V ⟶ W) (v : Γ(V,U)) :
    p'.valueOf g (shrink V f v) = a * baseMap f (p.valueOf g v) := by
  apply p'.at_self.1
  change p'.valueOf g (shrink V f v) • p'.section₀ = _ • p'.section₀
  refine (p'.valueOf_eq g _).symm.trans ?_
  change g.app O (V.presheaf.map f.op v) = _
  rw [Hom.naturality_apply,p.valueOf_eq,Scheme.Modules.map_smul]
  change _ • (p.restrict f).section₀ = _
  rw [show (p.restrict f).section₀ = _ from h,← mul_smul,mul_comm]

theorem LineFrame.valueOf_combine (p : LineFrame W U) (g : V ⟶ W)
    (v w : Γ(V,U)) (x y : Γ(X,U)) :
    p.valueOf g (x • v + y • w) =
      x * p.valueOf g v + y * p.valueOf g w := by
  let H : Γ(V,U) →ₗ[Γ(X,U)] Γ(W,U) := ((sectionsFunctor U).map g).hom
  change p.synthesis.symm (H _) = x * p.synthesis.symm (H _) + y * p.synthesis.symm (H _)
  rw [map_add,H.map_smul,H.map_smul,map_add,_root_.map_smul,_root_.map_smul,
    smul_eq_mul,smul_eq_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
