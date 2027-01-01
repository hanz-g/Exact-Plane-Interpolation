import EPIPaperISexticOriginalCobleWNamedBidegreeTensorFrames
import EPIActualNativeCoverPairScalar
import EPIPaperISexticOriginalCobleWNamedDegreeVerticalSectionScalar

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeTensorCover EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
private abbrev e (n : ℤ) (q : ℕ) (p : Cell.{u}) :=
  originalCobleWNamedBidegreeCellFrame K v p_z n q p.1.down p.2.down

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_tensor_vertical_pair (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) (a k l : Ax.{u}) :
    NativeCoverPairScalar (originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r) (F K v p_z (n+m) (q+r)) (a,k) (a,l) := by
  let U := C K v p_z (a,k) ⊓ C K v p_z (a,l)
  let y := originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down
  let x₁ : Γ(W K v,U) := U.topIso.hom (↑(y^q) : Γ(U.toScheme,⊤))
  let x₂ : Γ(W K v,U) := U.topIso.hom (↑(y^r) : Γ(U.toScheme,⊤))
  let z : Γ(W K v,U) := U.topIso.hom (↑(y^(q+r)) : Γ(U.toScheme,⊤))
  have hz : x₁*x₂ = z := mapped_unit_pow_add U.topIso.hom.hom y q r
  have hT := original_Coble_W_named_tensor_section_pair_scalar K v p_z n q m r (a,k) (a,l) x₁ x₂
    (original_Coble_W_named_degree_vertical_section_scalar K v p_z n q a k l)
    (original_Coble_W_named_degree_vertical_section_scalar K v p_z m r a k l)
  rw [hz] at hT
  exact @nativeCoverPairScalar_intro (W K v) (siteTensor (Dn K v p_z n q) (Dn K v p_z m r))
    (Dn K v p_z (n+m) (q+r)) Cell.{u} (C K v p_z)
    (originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r) (F K v p_z (n+m) (q+r)) (a,k) (a,l) z hT
    (original_Coble_W_named_degree_vertical_section_scalar K v p_z (n+m) (q+r) a k l)

end EPIPaperISexticProj.E0AlgebraicSpecialization
