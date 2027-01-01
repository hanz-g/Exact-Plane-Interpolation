import EPIPaperIScalarRowRestriction

/-! On every restriction in the adapted basis the projected coordinates have diagonal transition with the expected exponents. -/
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


def Chart.scalarEntry (C : Chart j q L.obj) (p : LineFrame P.obj C.domain) (g : V ⟶ P.obj)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :=
  EPI.Elliptic.Scalar.pair (p.valueOf g (C.pair false)) (p.valueOf g (C.pair true))
    (coords C.affine C.pair C.twist s) i

theorem Chart.scalar_change
    (r : shrink V f (C.pair true) = d • A.pair true + b • A.pair false)
    (v : p.transition p' f w) (l : C.twist.transition A.twist f a)
    (g : V ⟶ P.obj) (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :
    A.scalarEntry p' g s i =
      (w^(m-i.val) * d^i.val * a) * baseMap f (C.scalarEntry p g s i) := by
  obtain ⟨h,k⟩ := Chart.project_transition r v g
  rw [mul_comm b] at k
  unfold Chart.scalarEntry
  rw [Chart.coord_transition r l,map_pair]
  exact pair_change h k _ _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
