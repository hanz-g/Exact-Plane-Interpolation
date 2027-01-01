import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The four *actual* Euler cells on W obtained from the genuine
horizontal arrow and a given genuine vertical arrow into the binary
Proj. A cover and the mixed edge containment do not require assuming
the vertical arrow already exhibits a product or identifies a chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev p_y := originalCobleDVRSecondWToBinaryGamma K v
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)

abbrev originalCobleDVRSecondWActualEulerCell (p_z : W K v ⟶ Proj (grade K))
    (i j : Fin 2) : (W K v).Opens :=
  (p_y K v ⁻¹ᵁ D K i) ⊓ (p_z ⁻¹ᵁ D K j)

theorem originalCobleDVRSecondWActualEulerCells_cover (p_z : W K v ⟶ Proj (grade K)) :
    (⨆ i : Fin 2 × Fin 2, originalCobleDVRSecondWActualEulerCell K v p_z i.1 i.2) = ⊤ := by
  let X : Fin 2 → Poly K := MvPolynomial.X
  have hx : (⨆ i : Fin 2, D K i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade K) X (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hx.ge (Opens.mem_top ((p_y K v) x)))
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hx.ge (Opens.mem_top (p_z x)))
  exact Opens.mem_iSup.mpr ⟨(i,j),(Opens.mem_inf.mpr
    ⟨(Scheme.Hom.mem_preimage (p_y K v)).mpr hi,(Scheme.Hom.mem_preimage p_z).mpr hj⟩)⟩

theorem originalCobleDVRSecondWActualEulerCells_mixed_edge (p_z : W K v ⟶ Proj (grade K))
    (i j k l : Fin 2) :
    originalCobleDVRSecondWActualEulerCell K v p_z i j ⊓
      originalCobleDVRSecondWActualEulerCell K v p_z k l ≤
      originalCobleDVRSecondWActualEulerCell K v p_z i l :=
  le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)

end EPIPaperISexticProj.E0AlgebraicSpecialization
