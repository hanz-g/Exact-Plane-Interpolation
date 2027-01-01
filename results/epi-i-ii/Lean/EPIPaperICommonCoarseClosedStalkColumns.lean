import EPIPaperICommonCoarseScalarExtension
import EPIPaperICommonPlumbingLiftNodes

/-! I, §7.5. An affine presentation of the total sheaf recovers completed stalks of its actual pullback to the closed fibre. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The actual completed germ is scalar extension of the affine module of sections. -/
open IsLocalRing Specialization AdicCompletion
variable (M : X.Modules) (x : X)

abbrev atHat (hx : x ∈ U) : Γ(X,U) →+* formalRing (X.presheaf.stalk x) :=
  (algebraMap _ (formalRing (X.presheaf.stalk x))).comp (X.presheaf.germ U x hx).hom

theorem extends_hat [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (hx : x ∈ U) (u : IsAffineOpen U) :
    Extends (atHat x hx) (fun s => germHat M x hx s) := by
  let I := maximalIdeal (X.presheaf.stalk x)
  have := finite_stalk M x
  have b : IsBaseChange (formalRing (X.presheaf.stalk x)) (of I (M.presheaf.stalk x)) := by
    apply IsBaseChange.of_equiv (ofTensorProductEquivOfFiniteNoetherian I _)
    intro s
    rw [ofTensorProductEquivOfFiniteNoetherian_apply,ofTensorProduct_tmul,one_smul]
  let y : U := ⟨x,hx⟩
  let _ := X.presheaf.algebra_section_stalk y
  let _ := M.moduleSectionStalk y
  have := M.isScalarTower_sectionStalk y
  exact (Extends.of_map (M.isBaseChange_germₗ y u)).trans (Extends.of_map b)
end

section
/-! I, §7.5. Complete the actual pullback of an affine section at a point of the closed fibre. -/
open IsLocalRing Specialization Plumbing
variable (M : X.Modules) (i : Y ⟶ X) (y : Y)

theorem extends_pull [M.IsQuasicoherent] (u : IsAffineOpen U) (v : IsAffineOpen (i ⁻¹ᵁ U)) :
    Extends (i.app U).hom (fun s => i.pullbackSections M U s) := by
  have d : i.appLE U (i ⁻¹ᵁ U) le_rfl = i.app U := by simp [Scheme.Hom.appLE]
  simp_rw [← Scheme.Hom.pullbackSectionsLE_self,← d]
  let r := (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
  let _ := r.toAlgebra
  let _ := Module.compHom Γ((pullback i).obj M,i ⁻¹ᵁ U) r
  have : IsScalarTower Γ(X,U) Γ(Y,i ⁻¹ᵁ U) Γ((pullback i).obj M,i ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : Γ(M,U) →ₗ[Γ(X,U)] Γ((pullback i).obj M,i ⁻¹ᵁ U) :=
    { toFun := i.pullbackSectionsLE M U (i ⁻¹ᵁ U) le_rfl
      map_add' := map_add _
      map_smul' := (i.pullbackSectionsLE M U (i ⁻¹ᵁ U) le_rfl).map_smulₛₗ }
  exact ⟨l,fun _ => rfl,i.isBaseChange_pullbackSectionsLE M u v le_rfl (fun _ => rfl) l
    (fun _ => rfl)⟩

abbrev completedMap [IsClosedImmersion i] :=
  closedMap (l:=(i.stalkMap y).hom) (i.stalkMap_surjective y)

theorem extends_closed [IsLocallyNoetherian Y] [M.IsFinitePresentation]
    [IsClosedImmersion i] (hy : i y ∈ U) (u : IsAffineOpen U) :
    Extends ((completedMap i y).comp (atHat (i y) hy))
      (fun s => germHat ((pullback i).obj M) y (U:=i ⁻¹ᵁ U) hy (i.pullbackSections M U s)) := by
  have v := u.preimage i
  have e : (completedMap i y).comp (atHat (i y) hy) =
      (atHat y (U:=i ⁻¹ᵁ U) hy).comp (i.app U).hom := by
    apply RingHom.ext
    intro r
    simp only [completedMap,atHat,RingHom.comp_apply,closedMap_of]
    exact congrArg (algebraMap _ (formalRing (Y.presheaf.stalk y))) (i.germ_stalkMap_apply U y hy r)
  rw [e]
  exact (extends_pull M i u v).trans (extends_hat ((pullback i).obj M) y (U:=i ⁻¹ᵁ U) hy v)
end

section
/-! I, §7.5. Read off the completed closed stalk of a finite column presentation without assuming flat pullback. -/
open IsLocalRing Specialization Plumbing
variable (M : X.Modules) (i : Y ⟶ X) (y : Y)
variable {ι : Type} [Finite ι] (F : ι → X.Modules)
    [∀ j, (F j).IsFinitePresentation]

abbrev showGerm (hx : x ∈ U)
    (a : Γ(M,U) ≃ₗ[Γ(X,U)] (∀ j, Γ(F j,U))) (v : Γ(M,U)) : ∀ j, hat (F j) x :=
  fun j => germHat (F j) x hx (a v j)

theorem extends_columns [IsLocallyNoetherian X] (hx : x ∈ U) (u : IsAffineOpen U)
    (a : Γ(M,U) ≃ₗ[Γ(X,U)] (∀ j, Γ(F j,U))) :
    Extends (atHat x hx) (showGerm M F hx a) := by
  have h := Extends.pi (v:=fun j => germHat (F j) x hx) (fun j => extends_hat (F j) x hx u)
  exact h.congr a (.refl _ _)

variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsClosedImmersion i]

theorem cut_columns [M.IsFinitePresentation]
    (q : IsPullback i b π (Completion.center K)) (hy : i y ∈ U) (u : IsAffineOpen U)
    (a : Γ(M,U) ≃ₗ[Γ(X,U)] (∀ j, Γ(F j,U)))
    {D P : Type u} [CommRing D] [AddCommGroup P] [Module D P]
    {ρ : formalRing (Y.presheaf.stalk y) →+* D}
    (w : (∀ j, hat (F j) (i y)) →ₛₗ[ρ.comp (completedMap i y)] P)
    (e : ∀ v, w v = 0 ↔ ∃ r, localBase π (i y) PowerSeries.X • r = v) :
    ∃ d : hat ((pullback i).obj M) y →ₛₗ[ρ] P, Function.Injective d ∧ ∀ v,
      d (germHat _ y (U:=i ⁻¹ᵁ U) hy (i.pullbackSections M U v)) = w (showGerm M F hy a v) := by
  have h := extends_columns M F hy u a
  exact h.specialize (extends_closed M i y hy u)
    (closed_surjective (l:=(i.stalkMap y).hom) (i.stalkMap_surjective y))
    (closed_kernel (l:=(i.stalkMap y).hom) (i.stalkMap_surjective y) (stalk_kernel q y)) w e
end

end
end EPI.FastChain.Coarse
