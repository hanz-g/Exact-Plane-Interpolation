import EPIPaperISexticOriginalCobleDVRProjectiveMarks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The actual closed graphs define the relative ten-center ideal sheaf on
the same projective plane. Its support lies inside the native X₀ chart,
and its restriction to the open complement is the unit ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
local notation "Dvr" => PowerSeries K
local notation "P" => originalCobleDVRPlane K
local notation "G" => originalCobleDVRPlaneGrading K
local notation "U" => originalCobleDVRPlane_X₀Open K

theorem originalCobleDVRProjectiveMark_isClosedImmersion (v : Fin 10 → K × K) (i : Fin 10) :
    IsClosedImmersion (originalCobleDVRProjectiveMark K v i) := by
  let f := originalCobleDVRProjectiveMark K v i
  let g := Proj.toSpecCoeff (R := Dvr) G
  let _ : IsSeparated g := by
    change IsSeparated (Proj.toSpecCoeff (R := Dvr) G)
    rw [Proj.toSpecCoeff_def]
    infer_instance
  let _ : IsClosedImmersion (f ≫ g) :=
    (originalCobleDVRProjectiveMark_is_section K v i).symm ▸
      (inferInstance : IsClosedImmersion (𝟙 (Spec (CommRingCat.of Dvr))))
  exact IsClosedImmersion.of_comp f g

def originalCobleDVRProjectiveCenter (v : Fin 10 → K × K) : (P).IdealSheafData :=
  ⨅ i : Fin 10, (originalCobleDVRProjectiveMark K v i).ker

private theorem dvrProjectiveMark_kernel_support (v : Fin 10 → K × K) (i : Fin 10) :
    ((originalCobleDVRProjectiveMark K v i).ker.support : Set P) =
      Set.range (originalCobleDVRProjectiveMark K v i) := by
  let f := originalCobleDVRProjectiveMark K v i
  let _ : IsClosedImmersion f := originalCobleDVRProjectiveMark_isClosedImmersion K v i
  let _ : QuasiCompact f := inferInstanceAs (QuasiCompact f)
  change (f.ker.support : Set P) = Set.range f
  rw [Scheme.Hom.support_ker f, f.isClosedEmbedding.isClosed_range.closure_eq]

private theorem relativeSupport_inf_subset {X : Scheme.{u}} (I J : X.IdealSheafData) :
    ((I ⊓ J).support : Set X) ⊆ (I.support : Set X) ∪ (J.support : Set X) := by
  have h : I*J ≤ I ⊓ J := Scheme.IdealSheafData.le_def.mpr fun W => by
    change I.ideal W * J.ideal W ≤ I.ideal W ⊓ J.ideal W
    exact Ideal.mul_le_inf
  calc
    ((I ⊓ J).support : Set X) ⊆ ((I*J).support : Set X) :=
      Scheme.IdealSheafData.support_antitone h
    _ = (I.support : Set X) ∪ (J.support : Set X) := by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]

theorem originalCobleDVRProjectiveCenter_support_in_X₀ (v : Fin 10 → K × K) :
    ((originalCobleDVRProjectiveCenter K v).support : Set P) ⊆ (U : Set P) := by
  classical
  let J : Fin 10 → (P).IdealSheafData := fun i => (originalCobleDVRProjectiveMark K v i).ker
  have hmark (i : Fin 10) : ((J i).support : Set P) ⊆ (U : Set P) := by
    let f := originalCobleDVRProjectiveMark K v i
    intro z hz
    change z ∈ (f.ker.support : Set P) at hz
    have hrange : (f.ker.support : Set P) = Set.range f := dvrProjectiveMark_kernel_support K v i
    rw [hrange] at hz
    obtain ⟨x, rfl⟩ := hz
    have hp : f ⁻¹ᵁ U = ⊤ := originalCobleDVRProjectiveMark_preimage_X₀ K v i
    change x ∈ f ⁻¹ᵁ U
    rw [hp]
    trivial
  have hFin : (Finset.univ : Finset (Fin 10)).inf J = iInf J := by
    apply le_antisymm
    · exact le_iInf fun i => Finset.inf_le (f := J) (Finset.mem_univ i)
    · exact Finset.le_inf fun i _ => iInf_le J i
  have hbound : ∀ s : Finset (Fin 10), ((s.inf J).support : Set P) ⊆ (U : Set P) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty, Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
      exact Set.empty_subset _
    | insert i s _hi ih =>
      rw [Finset.inf_insert]
      intro z hz
      rcases relativeSupport_inf_subset (J i) (s.inf J) hz with ha | hb
      · exact hmark i ha
      · exact ih hb
  change ((iInf J).support : Set P) ⊆ _
  rw [← hFin]
  exact hbound Finset.univ

theorem originalCobleDVRProjectiveCenter_baseCover (v : Fin 10 → K × K) :
    U ⊔ (originalCobleDVRProjectiveCenter K v).support.compl = ⊤ := by
  apply top_unique
  intro z _
  change z ∈ U ∨ z ∉ (originalCobleDVRProjectiveCenter K v).support
  by_cases hz : z ∈ (originalCobleDVRProjectiveCenter K v).support
  · exact Or.inl (originalCobleDVRProjectiveCenter_support_in_X₀ K v hz)
  · exact Or.inr hz

theorem originalCobleDVRProjectiveCenter_complement_unit (v : Fin 10 → K × K) :
    (originalCobleDVRProjectiveCenter K v).comap
      (Scheme.Opens.ι (X := P) (originalCobleDVRProjectiveCenter K v).support.compl) = ⊤ := by
  let I := originalCobleDVRProjectiveCenter K v
  let V : (P).Opens := I.support.compl
  change I.comap (Scheme.Opens.ι (X := P) V) = ⊤
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply bot_unique
  intro z hz
  have hIz : V.ι z ∈ I.support := by
    rw [Scheme.IdealSheafData.support_comap] at hz
    exact hz
  exact False.elim ((show V.ι z ∉ I.support from z.property) hIz)

end EPIPaperISexticProj.E0AlgebraicSpecialization
