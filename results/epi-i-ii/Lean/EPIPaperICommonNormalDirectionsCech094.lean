import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear

/-! I, 2.6. Transition cocycles in sheaf cohomology, entries and coboundaries. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open CategoryTheory.Limits Opposite
open TauCeti TauCeti.CategoryTheory
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {ι : Type u} (U : ι → X.Opens)

section
/-! Paper I, Proposition 2.6. The actual transition cocycle and its entries on overlaps. -/
/-- The complex computing cohomology from this affine cover. -/
abbrev cochains (F : X.Modules) :=
  (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor K).obj F)

abbrev transitions (F : X.Modules) := (cochains K U F).cycles 1

variable {F G : X.Modules}

/-- Map a transition cocycle on every overlap, preserving its cocycle condition. -/
def mapTransition (f : F ⟶ G) : transitions K U F ⟶ transitions K U G :=
  HomologicalComplex.cyclesMap
    ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor K).map f)) 1

abbrev overlapOpen (a : Fin 2 → ι) : X.Opens := ∏ᶜ fun j => U (a j)

def projectEntry (F : X.Modules) (a : Fin 2 → ι) :
    (cochains K U F).X 1 ⟶
      ((sectionsBasePresheafFunctor K).obj F).obj (op (overlapOpen U a)) :=
  (cechXIso U ((sectionsBasePresheafFunctor K).obj F) 1).hom ≫ Pi.π _ a

def entry (z : transitions K U F) (a : Fin 2 → ι) : Γ(F,overlapOpen U a) :=
  projectEntry K U F a ((cochains K U F).iCycles 1 z)

theorem entry_map (f : F ⟶ G) (z : transitions K U F) (a : Fin 2 → ι) :
    entry K U (mapTransition K U f z) a =
      f.app (overlapOpen U a) (entry K U z a) := by
  let α := (sectionsBasePresheafFunctor K).map f
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i ((cechComplexFunctor U).map α) 1) z
  have h' := ConcreteCategory.congr_hom
    (cechComplexFunctor_map_f_comp_cechXIso_hom_π U α 1 a)
    ((cochains K U F).iCycles 1 z)
  exact (congrArg (fun t => projectEntry K U G a t) h).trans h'
end

section
/-! Paper I, Proposition 2.6. Representatives, coboundaries and the map to actual sheaf cohomology. -/
variable (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
  (hc : ⨆ i, U i = ⊤) {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- Send a transition cocycle, before taking a quotient by changes of trivialization,
to its actual sheaf cohomology class. -/
def transitionClass (z : transitions K U F) : Cohomology F 1 :=
  homologyCechComplexLinearEquiv (S := K) U hU hc F 1 ((cochains K U F).homologyπ 1 z)

theorem transition_surjective :
    Function.Surjective (transitionClass K U hU hc (F := F)) :=
  (homologyCechComplexLinearEquiv (S := K) U hU hc F 1).surjective.comp
    ((ModuleCat.epi_iff_surjective ((cochains K U F).homologyπ 1)).mp inferInstance)

theorem transition_natural (f : F ⟶ G) (z : transitions K U F) :
    transitionClass K U hU hc (mapTransition K U f z) =
      cohomologyMapBaseLinear K X f 1 (transitionClass K U hU hc z) := by
  let φ := (cechComplexFunctor U).map ((sectionsBasePresheafFunctor K).map f)
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 1) z
  refine (congrArg (homologyCechComplexLinearEquiv (S := K) U hU hc G 1) h.symm).trans ?_
  rw [cohomologyMapBaseLinear_apply]
  exact homologyCechComplexLinearEquiv_naturality (S := K) U hU hc f 1
    ((cochains K U F).homologyπ 1 z)

theorem transition_zero_iff (z : transitions K U F) :
    transitionClass K U hU hc z = 0 ↔
      ∃ a : (cochains K U F).X 0, (cochains K U F).toCycles 0 1 a = z := by
  let L := cochains K U F
  let S := ShortComplex.mk (L.toCycles 0 1) (L.homologyπ 1) (L.toCycles_comp_homologyπ 0 1)
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp
    (S.exact_of_g_is_cokernel (L.homologyIsCokernel 0 1 ((ComplexShape.up ℕ).prev_eq' (by simp))))
  unfold transitionClass
  rw [map_eq_zero_iff _ (homologyCechComplexLinearEquiv (S := K) U hU hc F 1).injective]
  exact h z
end

end
end EPI.Incidence.NormalDirections.Tangent
