import EPIParameterGenerators

/-! The actual reduction row with any number of base parameters. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {X Y : Scheme.{u}} {ι : Type v} {A B : X.Modules} (i : Y ⟶ X)

theorem Generates.map {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} {P Q : C} {d : ι → (P ⟶ Q)} (h : Generates d)
    (e : F ⊣ G) : Generates (fun j => F.map (d j)) := by
  intro T a b hab
  apply (e.homEquiv Q T).injective
  apply h
  intro j
  rw [← e.homEquiv_naturality_left,← e.homEquiv_naturality_left,hab]

theorem Generates.restrict {P Q : X.Modules} {d : ι → (P ⟶ Q)} (h : Generates d) :
    Generates (fun j => (pullback i).map (d j)) :=
  h.map (pullbackPushforwardAdjunction i)

open CategoryTheory.Limits hiding pullback

abbrev firstIdeal := kernel (quotient i)
abbrev firstInclusion : firstIdeal i ⟶ line X := kernel.ι (quotient i)

variable [IsClosedImmersion i]

def reductionRow : ExtRow (firstIdeal i) (central i) where
  E := line X
  i := firstInclusion i
  p := quotient i
  w := kernel.condition _
  short := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) (by
    change Mono (kernel.ι (quotient i))
    infer_instance) (reduce_epi i)

theorem generators (s : ι → Γ(X,⊤))
    (h : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s))) :
    ∃ d : ι → ((reductionRow i).E ⟶ firstIdeal i), Generates d ∧
      ∀ j, d j ≫ (reductionRow i).i = globalSectionsSmul (reductionRow i).E (s j) := by
  have hz (j : ι) : i.appTop (s j) = 0 :=
    (Scheme.IdealSheafData.ofIdealTop_le_ker_iff i (Ideal.span (Set.range s))).mp h.ge
      (Ideal.subset_span (Set.mem_range_self j))
  have w (j : ι) : globalSectionsSmul (line X) (s j) ≫ quotient i = 0 := by
    rw [globalSectionsSmul_naturality]
    have u : globalSectionsSmul (central i) (s j) = 0 := by
      rw [central,← pushforward_map_globalSectionsSmul,hz,globalSectionsSmul_zero,Functor.map_zero]
    rw [u,comp_zero]
  let d (j : ι) := kernel.lift (quotient i) _ (w j)
  have hd (j : ι) : d j ≫ firstInclusion i = globalSectionsSmul (line X) (s j) :=
    kernel.lift_ι _ _ _
  exact ⟨d,parameter_generates i s (firstInclusion i) d h (kernel.condition _) hd,hd⟩

end
end EPI.ExtRow
