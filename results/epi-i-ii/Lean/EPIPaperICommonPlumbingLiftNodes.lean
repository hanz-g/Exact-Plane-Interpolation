import EPIPaperICommonPlumbingFibreStalk
import EPIPaperICommonCoordinateLaurentPoint

/-! I, §7.1. In both completed total rings lift the given axes to coordinates with product in the base DVR. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}

section
/-! I, §7.1. All four arcs have their given base map to the coefficient field. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate
variable {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R} {D : FourPoint ρ p b}

theorem arc_over (a : K) :
    Completion.arc a ≫ base K = Spec.map (CommRingCat.ofHom PowerSeries.C) := by
  rw [Completion.arc,base,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (FirstRank.point_constant a)

theorem branch_over (A : Reciprocal D) (i : Fin 3) :
    (A.branch i ≫ D.ν) ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C) := by
  rw [Category.assoc,D.base,Reciprocal.branch,Category.assoc,A.ground,arc_over]

theorem fourth_over (A : Reciprocal D) :
    (A.lastBranch ≫ D.ν) ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C) := by
  have e := congrArg (fun s : R ⟶ Spec (.of K) => A.e.inv ≫ s) A.ground_eq.symm
  rw [Iso.inv_hom_id_assoc] at e
  rw [Category.assoc,D.base,Reciprocal.lastBranch,Category.assoc,Reciprocal.atLast,
    Category.assoc,e,
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over]
  exact arc_over _
end

section
/-! I, §7.1. The actual local homomorphism to the formal node meets every lifting condition. -/
variable {f g : Spec (.of (PowerSeries K)) ⟶ Z} {x : Z}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

abbrev localBase (π : Y ⟶ Spec (.of (PowerSeries K))) (y : Y) :=
  completedBase (atBase π y)

abbrev specializeAt (i : Z ⟶ Y) [IsClosedImmersion i] (t : Completion.PairedAt x f g) :=
  nodeMap (l:=(i.stalkMap x).hom) (i.stalkMap_surjective x) t.equiv

theorem actual_cut (t : Completion.PairedAt x f g)
    (e : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (q : IsPullback i b π (Completion.center K)) :
    Cut (localBase π (i x)) (specializeAt i t) :=
  completed_cut (l:=(i.stalkMap x).hom) (i.stalkMap_surjective x)
    (stalk_kernel q x) t.equiv (fun c => by
      change PowerSeries.constantCoeff (nodeBranch K 0 (t.equiv (algebraMap _
        (formalRing (Z.presheaf.stalk x)) (i.stalkMap x (atBase π (i x) (PowerSeries.C c)))))) = _
      rw [reads_scalar t e q,PowerSeries.constantCoeff_C])
end

section
/-! I, §7.1. Lift the actual pair on a pointed relative curve. -/
variable {f g : Spec (.of (PowerSeries K)) ⟶ Z} {x : Z}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

/-- Special values are the prescribed axes, so their linear terms retain
the very same t and reciprocal t of the four-point calculation. -/
structure Lift (i : Z ⟶ Y) [IsClosedImmersion i] (π : Y ⟶ Spec (.of (PowerSeries K)))
    (t : Completion.PairedAt x f g) where
  u : formalRing (Y.presheaf.stalk (i x))
  v : formalRing (Y.presheaf.stalk (i x))
  c : PowerSeries K
  left : specializeAt i t u = axis K 0
  right : specializeAt i t v = axis K 1
  vanishes : PowerSeries.X ∣ c
  product : u * v = localBase π (i x) c

theorem at_point (t : Completion.PairedAt x f g)
    (e : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (q : IsPullback i b π (Completion.center K)) :
    Nonempty (Lift i π t) := by
  obtain ⟨u,v,c,h,k,n,w⟩ := smoothing (actual_cut t e q)
  exact ⟨⟨u,v,c,h,k,n,w⟩⟩
end

section
/-! I, §7.1. Both nodes have compatible lifting coordinates in the actual total space. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate
variable {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R} {D : FourPoint ρ p b}
variable [IsSeparated ρ] [IsSeparated b] [IsClosedImmersion i]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

theorem both_nodes (A : Reciprocal D) (q : IsPullback i b π (Completion.center K)) :
    Nonempty (Lift i π A.longPair) ∧ Nonempty (Lift i π A.shortPair) :=
  ⟨at_point _ (branch_over A 0) q,at_point _ (branch_over A 2) q⟩
end

end
end EPI.FastChain.Plumbing
