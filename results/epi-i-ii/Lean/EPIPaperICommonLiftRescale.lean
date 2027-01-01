import EPIPaperICommonLiftRestrictedUnit

/-! Scale the equation and the frame together on all opens. The comparison is compatible with smaller opens. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {M : X.Modules} (C : Realized K M)
  {Y : Scheme.{u}} (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (Thickening.central j)) (N : InvertibleSheaf Y) (e : M ≅ (pullback j).obj N.obj)
  (hp : T.p = Thickening.quotient j)


open BinaryFrame
variable (d : M ≅ (pullback j).obj N.obj)
  (a : Γ(Y,⊤)ˣ)
  (ha : e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀)


def times {Z : Scheme.{u}} {F : Z.Modules} {U : Z.Opens} (a : Γ(Z,⊤)ˣ) (s : Γ(F,U)) :
    Γ(F,U) := (resUnit a U).val • s

theorem restrict_times {Z : Scheme.{u}} {F : Z.Modules} {U V : Z.Opens}
    (a : Γ(Z,⊤)ˣ) (s : Γ(F,U)) (i : V ⟶ U) :
    F.presheaf.map i.op (times (F:=F) (U:=U) a s) =
      (resUnit a V).val • F.presheaf.map i.op s := by
  exact ((shrink F i).map_smulₛₗ (resUnit a U).val s).trans
    (congrArg (· • F.presheaf.map i.op s) (resUnit_map a i))

def scaledFrame {Z : Scheme.{u}} {F : Z.Modules} {U : Z.Opens}
    (a : Γ(Z,⊤)ˣ) (n : LineFrame F U) : LineFrame F U where
  section₀ := times (F:=F) (U:=U) a n.section₀
  frame := by
    intro V i
    rw [restrict_times]
    have k : Function.Bijective fun z : Γ(Z,V) => z * (resUnit a V).val := by
      let u := resUnit a V
      exact ⟨fun x y h => u.isUnit.mul_right_cancel h,fun y =>
        ⟨y * ↑u⁻¹,by change y * ↑u⁻¹ * u.val = y; rw [mul_assoc,Units.inv_mul,mul_one]⟩⟩
    convert (n.frame V i).comp k using 1
    funext r
    exact (mul_smul r (resUnit a V).val _).symm

variable {C j N e d a}

def Neighborhood.scale (ha : e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀)
    (P : Neighborhood C j N d) : Neighborhood C j N e where
  ambient := P.ambient
  region := P.region
  affine := P.affine
  inside := P.inside
  frame := scaledFrame a P.frame
  equation := times (F:=N.obj) (U:=P.ambient) a P.equation
  fiber := by
    refine Eq.trans ?_ (local_scale C j N e d a ha P.ambient).symm
    let F := j.pullbackSectionsLE N.obj P.ambient (j ⁻¹ᵁ P.ambient) le_rfl
    refine (j.pullbackSectionsLE_self N.obj _ _).symm.trans ?_
    refine (F.map_smulₛₗ (resUnit a P.ambient).val P.equation).trans ?_
    have k : (j.appLE P.ambient _ le_rfl).hom (resUnit a P.ambient).val =
        j.app P.ambient (resUnit a P.ambient).val := by
      exact ConcreteCategory.congr_hom j.appLE_eq_app _
    rw [k]
    exact congrArg ((j.app P.ambient (resUnit a P.ambient).val) • ·)
      ((j.pullbackSectionsLE_self N.obj _ _).trans P.fiber)

end
end EPI.Incidence.Coble.TwoWeights.Lift
