import EPIPaperIScalarScalarCoordinate

/-! Multiplying each diagonal coefficient by the corresponding tensor frame gives a canonical local section compatible on every affine subchart. -/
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


def Chart.targetBasis (C : Chart j q L.obj) (p : LineFrame P.obj C.domain) (i : Fin (m+1)) :=
  scalarBasis p C.upper C.twist m i.val

def Chart.scalarPiece (C : Chart j q L.obj) (p : LineFrame P.obj C.domain) (g : V ⟶ P.obj)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :
    Γ((scalarLine P M L m i.val).obj,C.domain) :=
  C.scalarEntry p g s i • (C.targetBasis p i).section₀

theorem Chart.piece_restrict (e : j ≫ q = 0) (f : A.domain ⟶ C.domain)
    (p : LineFrame P.obj C.domain) (p' : LineFrame P.obj A.domain)
    (g : V ⟶ P.obj) (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :
    (scalarLine P M L m i.val).obj.presheaf.map f.op (C.scalarPiece p g s i) =
      A.scalarPiece p' g s i := by
  obtain ⟨d,b,r⟩ := C.good.second f A.good
  obtain ⟨a,h⟩ := (C.twist.restrict f).ratio A.twist
  obtain ⟨w,k⟩ := (p.restrict f).ratio p'
  have l : C.twist.transition A.twist f a := h
  have v : p.transition p' f w := k
  have t : ((C.targetBasis p i).restrict f).section₀ =
      ((w:Γ(X,A.domain))^(m-i.val)*(d:Γ(X,A.domain))^i.val*(a:Γ(X,A.domain))) •
        (A.targetBasis p' i).section₀ :=
    scalar_basis_change v (Chart.upper_transition e r) l _ _
  rw [Chart.scalarPiece,Scheme.Modules.map_smul]
  change baseMap f (C.scalarEntry p g s i) • ((C.targetBasis p i).restrict f).section₀ = _
  rw [t,← mul_smul,mul_comm,Chart.scalarPiece,Chart.scalar_change r v l]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
