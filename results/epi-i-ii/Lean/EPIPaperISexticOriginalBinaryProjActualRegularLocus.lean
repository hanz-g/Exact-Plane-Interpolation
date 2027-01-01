import EPIPaperISexticOriginalSourceCoefficientGlobal

/-! The canonical regular subring at an original binary-Proj point is
the image of that actual local ring in the actual generic stalk. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)

def originalBinaryProjRegularSubring (x : P K) : Subring (P K).functionField :=
  ((P K).presheaf.stalkSpecializes
    ((genericPoint_spec (P K)).specializes (Set.mem_univ x))).hom.range

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjRegularSubring_mem_iff (x : P K) (r : (P K).functionField) :
    r ∈ originalBinaryProjRegularSubring K x ↔
      ∃ (U : (P K).Opens) (_ : x ∈ U) (hη : genericPoint (P K) ∈ U)
        (a : Γ(P K, U)), (P K).presheaf.germ U (genericPoint (P K)) hη a = r := by
  let X := P K
  let η := genericPoint X
  let h : η ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  let m := X.presheaf.stalkSpecializes h
  let T : CommRingCat.{u} := TopCat.Presheaf.stalk X.presheaf x
  change (∃ b : (↑T : Type u), m b = r) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨V, hx, a, ha⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf (x := x) b
    let hη := h.mem_open V.isOpen hx
    have e : m (X.presheaf.germ V x hx a) = X.presheaf.germ V η hη a :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hx h)) a
    exact ⟨V, hx, hη, a, e.symm.trans ((congrArg (fun y => m y) ha).trans hb)⟩
  · rintro ⟨V, hx, hη, a, ha⟩
    have e : m (X.presheaf.germ V x hx a) = X.presheaf.germ V η hη a :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hx h)) a
    exact ⟨X.presheaf.germ V x hx a, e.trans ha⟩

def originalBinaryProjRegularOpen (r : (P K).functionField) : (P K).Opens := by
  refine ⟨{x | r ∈ originalBinaryProjRegularSubring K x}, isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  obtain ⟨V, hxV, hη, a, ha⟩ := (originalBinaryProjRegularSubring_mem_iff K x r).mp hx
  exact Filter.mem_of_superset (V.isOpen.mem_nhds hxV) fun y hy =>
    (originalBinaryProjRegularSubring_mem_iff K y r).mpr ⟨V, hy, hη, a, ha⟩

end EPIPaperISexticProj
