import EPIActualDiskCodimension
import EPIPaperICommonFiniteRestore

/-! The only possible quotient of a limit is linear in the original section. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed


variable (i : Function.Injective v)


theorem unique_division (hf : f ≠ 0) (hs : s ≠ 0)
    {P : Submodule K Γ(strict v T,⊤)} {U : Submodule K Γ(strict (centres b) D,⊤)}
    (h : U ≤ restored e i D T f s a c P) :
    ∃! J : U →ₗ[K] P, Function.Injective J ∧
      ∀ x, plane e D x.val = f^a * s^c * (planeEquiv i T (J x).val).val := by
  let M := (restore i T f s a c).domRestrict P
  let Q := (plane e D).domRestrict U
  have m : Function.Injective M := (restore_inj i T hf hs a c).comp P.subtype_injective
  have n : Function.Injective Q := ((sections (centres b) D).subtype_injective.comp
    (planeEquiv e D).injective).comp U.subtype_injective
  have j (x : U) : ∃ t : P, M t = Q x := by
    obtain ⟨t,z,l⟩ := h x.property
    exact ⟨⟨t,z⟩,l⟩
  choose l k using j
  let J : U →ₗ[K] P := {
    toFun := l
    map_add' := fun x y => m (by rw [k,map_add,map_add,k,k])
    map_smul' := fun r x => m (by rw [k,_root_.map_smul,RingHom.id_apply,_root_.map_smul,k]) }
  refine ⟨J,⟨?_,fun x => (k x).symm⟩,?_⟩
  · intro x y g
    exact n ((k x).symm.trans ((congrArg M g).trans (k y)))
  intro L z
  exact LinearMap.ext fun x => m ((z.2 x).symm.trans (k x).symm)

end
end EPI.Incidence.Coble.TwoWeights.Disk
