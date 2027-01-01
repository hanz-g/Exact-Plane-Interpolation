import EPI.SeamLineSchemeCover

/-! Gluing the strict-transform pieces gives the integral compact two-chart projective line. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (b : Resolution V) (Q : NormalBase.Quartics (point e))

abbrev center : Scheme.{u} := (whole b Q).gluedCover.glued

def normalization : center b Q ≅ LineScheme.line K :=
  asIso ((whole b Q).fromGlued)

def includePiece (j : Label V) : affine (Surface (algebra Q j)) ⟶ center b Q :=
  (whole b Q).gluedCover.ι j

instance open_include (j : Label V) : IsOpenImmersion (includePiece b Q j) :=
  (whole b Q).gluedCover.ι_isOpenImmersion j

theorem on_piece (j : Label V) :
    includePiece b Q j ≫ (normalization b Q).hom = localMap Q j :=
  (whole b Q).ι_fromGlued j

theorem reached (x : center b Q) : ∃ j : Label V, ∃ y, includePiece b Q j y = x :=
  (whole b Q).gluedCover.ι_jointly_surjective x

theorem integral (K : Type u) [Field K] : IsIntegral (LineScheme.line K) := by
  let := IsLocalization.Away.isDomain (Common K) (X_ne_zero (R:=K))
  exact Scheme.isIntegral_pushout (pull (inc K)) (pull (opposite K))

theorem compact (K : Type u) [Field K] : CompactSpace (LineScheme.line K) := by
  infer_instance

theorem finite_pieces :
    ∃ s : Finset (Label V), ∀ x : center b Q, ∃ j ∈ s, ∃ y, includePiece b Q j y = x := by
  classical
  have t : CompactSpace (center b Q) :=
    (normalization b Q).inv.homeomorph.compactSpace
  obtain ⟨s,g⟩ := isCompact_univ.elim_finite_subcover
    (fun j : Label V => Set.range (includePiece b Q j))
    (fun j => IsOpenImmersion.isOpen_range _) (fun x _ => Set.mem_iUnion.mpr (reached b Q x))
  refine ⟨s,fun x => ?_⟩
  obtain ⟨j,hj,y,hy⟩ := Set.mem_iUnion₂.mp (g (Set.mem_univ x))
  exact ⟨j,hj,y,hy⟩

end
end EPI.Incidence.Coble.LineScheme
