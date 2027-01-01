import EPIPaperIScalarSections
import EPIPaperICommonSymmetricGlobal

/-! The global coordinates are characterized by their values on all local adapted frames. -/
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

variable [V.IsQuasicoherent] (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)


def scalarSection (h : (ShortComplex.mk j q z).ShortExact) (g : V ⟶ P.obj)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :=
  (scalar_exists h g s i).choose

theorem scalar_restrict (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1))
    (C : Chart j q L.obj) (p : LineFrame P.obj C.domain) :
    (scalarLine P M L m i.val).obj.presheaf.map C.domain.leTop.op
      (scalarSection h g s i) = C.scalarPiece p g s i :=
  (scalar_exists h g s i).choose_spec.1 ⟨C,p⟩

theorem scalar_read (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1))
    (C : Chart j q L.obj) (p : LineFrame P.obj C.domain) :
    (C.targetBasis p i).read (scalarSection h g s i) = C.scalarEntry p g s i :=
  ((C.targetBasis p i).read_eq _ _).mpr (scalar_restrict h g s i C p)

theorem scalar_add (s t : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :
    scalarSection h g (s+t) i = scalarSection h g s i + scalarSection h g t i := by
  symm
  apply (scalar_exists h g (s+t) i).choose_spec.2
  rintro ⟨C,p⟩
  dsimp only
  rw [map_add,scalar_restrict h g s i C p,scalar_restrict h g t i C p]
  have c : coords C.affine C.pair C.twist (s+t) =
      coords C.affine C.pair C.twist s + coords C.affine C.pair C.twist t := by
    simp only [coords,map_add]
  unfold Chart.scalarPiece Chart.scalarEntry
  rw [c,EPI.Elliptic.Scalar.pair_add,Pi.add_apply,add_smul]

theorem scalar_smul (s : Γ(symPow V m ⊗ L.obj,⊤)) (r : Γ(X,⊤)) (i : Fin (m+1)) :
    scalarSection h g (r • s) i = r • scalarSection h g s i := by
  symm
  apply (scalar_exists h g (r • s) i).choose_spec.2
  rintro ⟨C,p⟩
  dsimp only
  rw [Scheme.Modules.map_smul,scalar_restrict h g s i C p]
  simp only [Chart.scalarPiece,Chart.scalarEntry,coords_smul,pair_smul,Pi.smul_apply,smul_eq_mul,
    mul_smul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
