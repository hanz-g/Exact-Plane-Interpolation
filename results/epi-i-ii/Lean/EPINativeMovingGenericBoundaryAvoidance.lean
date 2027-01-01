import EPINativeGenericRestrictionNonzero
import EPINativeMovingBasisBoundaryRestriction
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-! The generic member of the same complete moving line avoids
the actual inverse-image closed subscheme of every specified
original prime component. The prime is not independently chosen
after scalar extension: the comparison is the canonical closed
subscheme base-change square and the actual iterated pullback
comparison of the native line. -/
namespace EPI.NativeMovingGenericBoundaryAvoidance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeMovingBasisBoundaryRestriction
open EPI.NativeGenericRestrictionNonzero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {n : ℕ}
local notation "L" => FractionRing (MvPolynomial (Fin n) k)
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

theorem actual_native_generic_moving_member_avoids_basechanged_boundary
    {X X' : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of L))]
    (g : X' ⟶ X)
    (H : IsPullback g (X' ↘ Spec (CommRingCat.of L))
      (X ↘ Spec (CommRingCat.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (D : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ a : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a) y = 0)
    (I : X.IdealSheafData) (y : CodimensionOnePoint X) (hy : (y : X) ∈ I.support)
    (b : Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤)) :
    let T := (actualMovingLine D).obj
    let T' := (Scheme.Modules.pullback g).obj T
    let I' := I.comap g
    let j' := I'.subschemeι
    let pb (t : Γ(T,⊤)) : Γ(T',⊤) := g.pullbackSections T ⊤ t
    let s : Γ(T',⊤) := pb (b 0) +
      ∑ i : Fin n, genericRate (k:=k) i • pb (b i.succ)
    j'.pullbackSectionsLE T' ⊤ ⊤ j'.preimage_top.ge s ≠ 0 := by
  classical
  intro T T' I' j' pb s
  let j := I.subschemeι
  let Z := I.subscheme
  let Z' := I'.subscheme
  let h : Z' ⟶ Z := Scheme.IdealSheafData.subschemeMap I' I g (I.le_map_comap g)
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨j ≫ X ↘ Spec (CommRingCat.of k)⟩
  let _ : Z'.Over (Spec (CommRingCat.of L)) := ⟨j' ≫ X' ↘ Spec (CommRingCat.of L)⟩
  let _ : j'.IsOver (Spec (CommRingCat.of L)) := ⟨rfl⟩
  let _ : IsProper (Z ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (IsProper (j ≫ X ↘ Spec (CommRingCat.of k)))
  let _ : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (CommRingCat.of k))
  let _ : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated (Z ↘ Spec (CommRingCat.of k))
  have HZ : IsPullback h (Z' ↘ Spec (CommRingCat.of L))
      (Z ↘ Spec (CommRingCat.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    I.isPullback_subschemeMap_comap (X ↘ Spec (CommRingCat.of k)) H
  have HJ : IsPullback j' h g j := I.isPullback_comap_subschemeι g
  let _ : SheafOfModules.isInvertible X T := (actualMovingLine D).property
  let Q : Z.Modules := (Scheme.Modules.pullback j).obj T
  let _ : Q.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pullback j).obj T).IsQuasicoherent)
  let Q' : Z'.Modules := (Scheme.Modules.pullback h).obj Q
  let jp (t : Γ(T,⊤)) : Γ(Q,⊤) := j.pullbackSections T ⊤ t
  let hpb (t : Γ(Q,⊤)) : Γ(Q',⊤) := h.pullbackSections Q ⊤ t
  let W : Z'.Modules := (Scheme.Modules.pullback j').obj T'
  let c : W ⟶ Q' := (Scheme.Modules.pullbackCompIsoOfCommSq HJ.toCommSq).hom.app T
  let cΓ := Scheme.Modules.Hom.appₗ c (⊤ : Z'.Opens)
  let ρ := j'.pullbackSectionsLE T' ⊤ ⊤ j'.preimage_top.ge
  have hScalar (a : L) :
      (j'.appLE ⊤ ⊤ j'.preimage_top.ge).hom (baseRingToGlobalSections L X' a) =
        baseRingToGlobalSections L Z' a := by
    have he : j'.appLE ⊤ ⊤ j'.preimage_top.ge = j'.appTop := j'.appLE_eq_app
    exact (congrArg (fun f : Γ(X',⊤) ⟶ Γ(Z',⊤) => f.hom (baseRingToGlobalSections L X' a)) he).trans
      (j'.appTop_baseRingToGlobalSections (R := L) a)
  let φ : Γ(T',⊤) →ₗ[L] Γ(Q',⊤) :=
    { toFun := fun u => cΓ (ρ u)
      map_add' := by intro u v; rw [map_add,map_add]
      map_smul' := by
        intro a u
        change cΓ (ρ (a • u)) = a • cΓ (ρ u)
        rw [base_smul_globalSections L X' T',ρ.map_smulₛₗ,hScalar,
          cΓ.map_smul,← base_smul_globalSections L Z' Q'] }
  have hRead (t : Γ(T,⊤)) :
      φ (pb t) = hpb (jp t) := by
    have hg : g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge t = pb t :=
      g.pullbackSectionsLE_top T t
    have hj : j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge t = jp t :=
      j.pullbackSectionsLE_top T t
    have hh (u : Γ(Q,⊤)) :
        h.pullbackSectionsLE Q ⊤ ⊤ h.preimage_top.ge u = hpb u :=
      h.pullbackSectionsLE_top Q u
    have hSquare : cΓ (ρ (g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge t)) =
        h.pullbackSectionsLE Q ⊤ ⊤ h.preimage_top.ge
          (j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge t) :=
      (Scheme.Modules.Hom.appₗ_apply c (⊤ : Z'.Opens) _).trans
        (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE HJ.toCommSq T
          ⊤ ⊤ g.preimage_top.ge ⊤ j.preimage_top.ge ⊤
          j'.preimage_top.ge h.preimage_top.ge t)
    calc
      φ (pb t) = cΓ (ρ (pb t)) := rfl
      _ = cΓ (ρ (g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge t)) :=
        congrArg (fun v : Γ(T',⊤) => cΓ (ρ v)) hg.symm
      _ = h.pullbackSectionsLE Q ⊤ ⊤ h.preimage_top.ge
          (j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge t) := hSquare
      _ = hpb (j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge t) := hh _
      _ = hpb (jp t) := congrArg hpb hj
  have hSome : jp (b 0) ≠ 0 ∨ ∃ i : Fin n, jp (b i.succ) ≠ 0 := by
    simpa only [Scheme.Hom.pullbackSectionsLE_top] using
      actual_native_moving_basis_boundary_restriction k D hMove I y hy b
  have hNZ := actual_native_generic_pulled_sections_nonzero (k:=k) (n:=n) h HZ Q
    (jp (b 0)) (fun i => jp (b i.succ)) hSome
  have hΦ : φ s = hpb (jp (b 0)) +
      ∑ i : Fin n, genericRate (k:=k) i • hpb (jp (b i.succ)) := by
    change φ (pb (b 0) + ∑ i : Fin n, genericRate (k:=k) i • pb (b i.succ)) = _
    rw [map_add,map_sum,hRead]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      (φ.map_smul _ _).trans (congrArg (genericRate (k:=k) i • ·) (hRead (b i.succ)))
  intro hz
  apply hNZ
  have hZero : φ s = 0 := by
    change cΓ (ρ s) = 0
    exact (congrArg cΓ hz).trans (map_zero cΓ)
  exact hΦ.symm.trans hZero

end
end EPI.NativeMovingGenericBoundaryAvoidance
