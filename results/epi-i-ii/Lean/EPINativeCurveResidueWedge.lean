import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import EPINativeCurveFinitePointAvoidance

/-! The genuine determinant wedge on an actual curve and its native
residue pullbacks. If one residue wedge is nonzero, all dependent
residue pairs lie in a finite set. This is the finite determinant
support needed for the moving-zero pencil, not an assumed finite
exception locus. -/
namespace EPI.NativeCurveResidueWedge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_global_wedge_pullback
    {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (n : ℕ) (m : Fin n → Γ(M,⊤)) :
    let A : X.Modules := (SheafOfModules.exteriorPower X.sheaf n).obj M
    let N := (Scheme.Modules.pullback f).obj M
    let a := M.exteriorPowerMk (R := X.sheaf) (op (⊤ : X.Opens)) m
    Scheme.Modules.Hom.app (X := Y)
      ((Scheme.Modules.pullbackExteriorPowerComparison f n).app M) ⊤
      (f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge a) =
      N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens))
        (fun i => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m i)) := by
  let A : X.Modules := (SheafOfModules.exteriorPower X.sheaf n).obj M
  let N : Y.Modules := (Scheme.Modules.pullback f).obj M
  let P : Y.Modules := (Scheme.Modules.pullback f).obj A
  let W : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf n).obj N
  let V : Y.Opens := f ⁻¹ᵁ (⊤ : X.Opens)
  let i : (⊤ : Y.Opens) ⟶ V := homOfLE f.preimage_top.ge
  let C : P ⟶ W := (Scheme.Modules.pullbackExteriorPowerComparison f n).app M
  let C' : P ⟶ W := (SheafOfModules.pullbackExteriorPowerComparison
    (pullbackPushforwardAdjunction f) n).app M
  let a : Γ(A,⊤) := M.exteriorPowerMk (R := X.sheaf) (op (⊤ : X.Opens)) m
  let w : Γ(P,V) := f.pullbackSections A ⊤ a
  let r : Fin n → Γ(N,V) := fun j => f.pullbackSections M ⊤ (m j)
  let w' : Γ(P,V) := ((pullbackPushforwardAdjunction f).unit.app A).val.app
    (op (⊤ : X.Opens)) a
  let r' : Fin n → Γ(N,V) := fun j =>
    ((pullbackPushforwardAdjunction f).unit.app M).val.app (op (⊤ : X.Opens)) (m j)
  have hC : C = C' := by
    change (Scheme.Modules.pullbackExteriorPowerComparison f n).app M = _
    rw [Scheme.Modules.pullbackExteriorPowerComparison_eq]
  have hw : w = w' := f.pullbackSections_apply A ⊤ a
  have hr : r = r' := funext fun j => f.pullbackSections_apply M ⊤ (m j)
  have hRaw' : Scheme.Modules.Hom.app (X := Y) C' V w' =
      N.exteriorPowerMk (R := Y.sheaf) (op V) r' := by
    change C'.val.app (op V) w' = N.exteriorPowerMk (R := Y.sheaf) (op V) r'
    exact SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
      (pullbackPushforwardAdjunction f) n M (op (⊤ : X.Opens)) m
  have hRaw : Scheme.Modules.Hom.app (X := Y) C V w =
      N.exteriorPowerMk (R := Y.sheaf) (op V) r :=
    (congrArg (fun c : P ⟶ W => Scheme.Modules.Hom.app (X := Y) c V w) hC).trans
      ((congrArg (fun z : Γ(P,V) => Scheme.Modules.Hom.app (X := Y) C' V z) hw).trans
        (hRaw'.trans (congrArg (fun z : Fin n → Γ(N,V) =>
          N.exteriorPowerMk (R := Y.sheaf) (op V) z) hr).symm))
  have hNat : Scheme.Modules.Hom.app (X := Y) C ⊤ (P.presheaf.map i.op w) =
      W.presheaf.map i.op (Scheme.Modules.Hom.app (X := Y) C V w) :=
    PresheafOfModules.naturality_apply C.val i.op w
  have hRestr : W.presheaf.map i.op (N.exteriorPowerMk (R := Y.sheaf) (op V) r) =
      N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens))
        (fun j => N.presheaf.map i.op (r j)) :=
    SheafOfModules.exteriorPower_obj_map_mk (R := Y.sheaf) N i.op r
  have hLeft : f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge a =
      P.presheaf.map i.op w := f.pullbackSectionsLE_apply A ⊤ ⊤ f.preimage_top.ge a
  have hRight : (fun j : Fin n => N.presheaf.map i.op (r j)) =
      (fun j : Fin n => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m j)) :=
    funext fun j => (f.pullbackSectionsLE_apply M ⊤ ⊤ f.preimage_top.ge (m j)).symm
  change Scheme.Modules.Hom.app (X := Y) C ⊤
      (f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge a) =
    N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens))
      (fun j => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m j))
  exact (congrArg (fun z : Γ(P,⊤) => Scheme.Modules.Hom.app (X := Y) C ⊤ z) hLeft).trans
    (hNat.trans ((congrArg (fun z : Γ(W,V) => W.presheaf.map i.op z) hRaw).trans
      (hRestr.trans (congrArg (fun z : Fin n → Γ(N,⊤) =>
        N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens)) z) hRight))))

theorem actual_native_rank_two_finite_residue_wedge_zeros
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (V : FiniteLocallyFreeSheaf.FixedRank X 2)
    (m : Fin 2 → Γ(V.obj.obj,⊤)) :
    let M : X.Modules := V.obj.obj
    let residueWedgeZero : X → Prop := fun x =>
      let f := X.fromSpecResidueField x
      let N := (Scheme.Modules.pullback f).obj M
      N.exteriorPowerMk (R := (Spec (X.residueField x)).sheaf)
        (op (⊤ : (Spec (X.residueField x)).Opens))
        (fun i => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m i)) = 0
    (∃ x, ¬ residueWedgeZero x) → {x | residueWedgeZero x}.Finite := by
  let M : X.Modules := V.obj.obj
  let A : X.Modules := (SheafOfModules.exteriorPower X.sheaf 2).obj M
  let D := (FiniteLocallyFreeSheaf.determinant X 2).obj V
  have hD : D.obj = A := FiniteLocallyFreeSheaf.determinant_obj_obj V
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X A := hD ▸ D.property
  let L : InvertibleSheaf X := ⟨A,inferInstance⟩
  let a : Γ(A,⊤) := M.exteriorPowerMk (R := X.sheaf) (op (⊤ : X.Opens)) m
  let residueWedgeZero : X → Prop := fun x =>
    let f := X.fromSpecResidueField x
    let N := (Scheme.Modules.pullback f).obj M
    N.exteriorPowerMk (R := (Spec (X.residueField x)).sheaf)
      (op (⊤ : (Spec (X.residueField x)).Opens))
      (fun i => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m i)) = 0
  change (∃ x, ¬ residueWedgeZero x) → {x | residueWedgeZero x}.Finite
  have hRead (x : X) :
      residueWedgeZero x ↔ x ∉ A.nonvanishingLocus a := by
    let Y := Spec (X.residueField x)
    let f : Y ⟶ X := X.fromSpecResidueField x
    let N : Y.Modules := (Scheme.Modules.pullback f).obj M
    let W : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf 2).obj N
    let w : Γ(W,⊤) := N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens))
      (fun i => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m i))
    let C : (Scheme.Modules.pullback f).obj A ⟶ W :=
      (Scheme.Modules.pullbackExteriorPowerComparison f 2).app M
    let ev := f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge
    have hEq : Scheme.Modules.Hom.app (X := Y) C ⊤ (ev a) = w :=
      actual_native_global_wedge_pullback f M 2 m
    let : IsIso C := inferInstanceAs
      (IsIso ((Scheme.Modules.pullbackExteriorPowerComparison f 2).app M))
    have hNV : x ∈ A.nonvanishingLocus a ↔ ev a ≠ 0 :=
      A.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero a (Opens.mem_top x)
    have hC : Function.Injective (Scheme.Modules.Hom.app (X := Y) C ⊤) :=
      (ConcreteCategory.bijective_of_isIso
        (Scheme.Modules.Hom.app (X := Y) C ⊤)).injective
    have hCzero : Scheme.Modules.Hom.app (X := Y) C ⊤ 0 = 0 :=
      map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := Y) C ⊤))
    change w = 0 ↔ x ∉ A.nonvanishingLocus a
    constructor
    · intro h hn
      exact (hNV.mp hn) (hC ((hEq.trans h).trans hCzero.symm))
    · intro h
      by_contra hz
      apply h
      apply hNV.mpr
      intro hv
      exact hz (hEq.symm.trans
        ((congrArg (fun t => Scheme.Modules.Hom.app (X := Y) C ⊤ t) hv).trans hCzero))
  rintro ⟨x,hx⟩
  have ha : a ≠ 0 := by
    intro h
    apply hx
    apply (hRead x).mpr
    have h0 : A.nonvanishingLocus a = ⊥ :=
      (congrArg (fun s : Γ(A,⊤) => A.nonvanishingLocus s) h).trans
        (Scheme.Modules.nonvanishingLocus_zero (M := A) (⊤ : X.Opens))
    intro hn
    exact (show x ∈ (⊥ : X.Opens) from h0 ▸ hn)
  exact (EPI.NativeCurveFinitePointAvoidance.actual_native_line_nonzero_section_finite_zero_support
    k L a ha).1.subset (fun z hz => (hRead z).mp hz)

end
end EPI.NativeCurveResidueWedge
