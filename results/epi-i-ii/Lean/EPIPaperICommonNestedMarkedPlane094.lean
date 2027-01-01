import EPIPaperICommonNefPlaneTower093
import EPIActualStructureVanishing
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import EPIPaperICommonNestedPicardLifting094

/-! I 2.6. Acyclicity and extension for the marked plane tower. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Higher cohomology of the unit sheaf on plane towers. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
variable (K : Type u) [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}

/-- Every regular point tower over the plane has vanishing higher
structure cohomology, with no general-position restriction. -/
theorem tower_acyclic (hV : Module.finrank K V = 3)
    (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
    (hT : IsRegularPointTower _ T)
    [X.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))] :
    Acyclic X := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  intro i
  let q (Z : Scheme.{u}) : unitLine Z ≅ (InvertibleSheaf.trivial Z).obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm
  apply (Scheme.Modules.subsingleton_cohomology_congr (q X) (i+1)).mpr
  obtain ⟨e⟩ := IsRegularPointTower.nonempty_cohomologyLinearEquiv_trivial K hT (i+1)
  suffices a : Subsingleton (Cohomology (InvertibleSheaf.trivial (Proj (homogeneousSubmodule K V))).obj (i+1)) from
    ⟨fun x y => e.symm.injective (a.elim (e.symm x) (e.symm y))⟩
  apply (Scheme.Modules.subsingleton_cohomology_congr (q _) _).mp
  apply (Scheme.Modules.subsingleton_cohomology_congr
    (Proj.unitIsoTwistingSheafZero (homogeneousSubmodule K V)) _).mpr
  exact Module.Basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (Module.finBasisOfFinrankEq K V hV) (by simp) (by omega)
end

section
/-! Paper I, Proposition 2.6. Extending negative curve classes on any marked plane tower. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
variable (K : Type u) [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
variable (r : X ⟶ Y) (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)

/-- A marking is required only on the generators of the special
fibre. All exceptional classes are taken as total transforms. -/
def TowerMarks : Prop :=
  (∃ H : LineBundleClass Y, LineBundleClass.pullback r H = totalClass (line K V) T 1 0) ∧
    ∀ i : Fin n, ∃ E : LineBundleClass Y,
      LineBundleClass.pullback r E = totalClass (line K V) T 0 (Pi.single i 1)

theorem tower_extension [IsAlgClosed K] (hV : Module.finrank K V = 3)
    (hT : IsRegularPointTower _ T) [X.Over (Spec (.of K))]
    [T.toBase.IsOver (Spec (.of K))] (marks : TowerMarks K r T) (L : InvertibleSheaf X) :
    ∃ N : InvertibleSheaf Y, Nonempty (L.obj ≅ (Scheme.Modules.pullback r).obj N.obj) := by
  obtain ⟨_,_,_,D,e⟩ := marked_plane K hV T hT
  apply marked_extension r D _ L
  constructor
  · rw [e]
    exact marks.1
  · intro i
    rw [e]
    obtain ⟨E,q⟩ := marks.2 i
    refine ⟨E,q.trans ?_⟩
    apply congrArg (totalClass (line K V) T 0)
    ext j
    by_cases a : j = i <;> simp [a]
end

end
end EPI.Incidence.NormalDirections.Nested
