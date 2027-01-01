import EPIPaperISexticOriginalCobleGammaP20SignedInsertionFramed

/-! Global cofinal same-original inclusion on the actual binary cover.
Use the native bundled coefficient and the same-inclusion gluer
through the actual original two-axis cover. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev X := Proj (grade K)
private abbrev J := originalCobleGammaBinaryOldIdeal K
private abbrev H := originalCobleGammaP20TargetTwist K
private abbrev L := originalCobleGammaP20SourceTwist K

theorem actual_original_Coble_binary_J_power_twist_is_signed_twist (d m : ℕ) :
    ∃ e : product ((J K)^m) (H K d) ≅ L K d m,
      e.hom ≫ originalCobleGammaP20PowerInsertion K d m = productι ((J K)^m) (H K d) := by
  refine native_product_iso_of_cofinal_same_regular_coefficient ((J K)^m)
    (originalCobleGammaP20PowerInsertion K d m) ?_
  intro T x
  let a : Fin 2 → Poly K := MvPolynomial.X
  have cover : (⨆ i : Fin 2, Proj.basicOpen (grade K) (a i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade K) a (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover.ge (Opens.mem_top x.val))
  let Q := T ⊓ Proj.basicOpen (grade K) (a i)
  have hx : x.val ∈ Q := ⟨x.property,hi⟩
  obtain ⟨U,hU,hxU,hSub⟩ := exists_isAffineOpen_mem_and_subset hx
  let V : (X K).affineOpens := ⟨U,hU⟩
  have hU' : V.val ≤ Proj.basicOpen (grade K) (a i) := hSub.trans inf_le_right
  have hai : a i ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)
  have hP := original_Coble_Gamma_J_power_principal_on_actual_degree_one_chart K V (a i) hai hU' m
  exact ⟨V,hSub.trans inf_le_left,hxU,_,hP.1,hP.2,
    ⟨originalCobleGammaP20SignedInsertionFramedCoefficient K d m V.val (a i) hai hU'⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
