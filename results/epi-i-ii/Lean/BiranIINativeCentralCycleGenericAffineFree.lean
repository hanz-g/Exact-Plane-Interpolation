import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Localization.Free

/-! Native generic freeness on an actual affine neighbourhood of
the generic point of an integral scheme. This uses only the
finite-presentation/localization theorem, not a projective embedding
or a selected global basis on the original curve. -/
namespace BiranII.NativeCentralCycleGenericAffineFree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- An actual finitely presented module on an integral scheme has
free sections on an actual affine open containing the generic point. -/
theorem actual_native_central_cycle_generic_affine_free
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) [M.IsFinitePresentation] :
    ∃ V : X.Opens, IsAffineOpen V ∧ genericPoint X ∈ V ∧
      Module.Free Γ(X,V) Γ(M,V) := by
  obtain ⟨U,hU,hη,_⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := genericPoint X) (TopologicalSpace.Opens.mem_top _)
  let _ : Nonempty U := ⟨⟨genericPoint X,hη⟩⟩
  let R := Γ(X,U)
  let W := Γ(M,U)
  let _ : IsDomain R := inferInstanceAs (IsDomain Γ(X,U))
  let _ : Module.FinitePresentation R W := M.finitePresentation_sections_of_isAffineOpen U hU
  obtain ⟨p,hp⟩ := Module.freeLocus_nonempty (R := R) (M := W)
  let _ : Module.Free (Localization.AtPrime p.asIdeal)
    (LocalizedModule p.asIdeal.primeCompl W) := Module.mem_freeLocus.mp hp
  obtain ⟨a,ha,hFree,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W)
    (Localization.AtPrime p.asIdeal)
  have ha0 : a ≠ 0 := fun h => ha (h.symm ▸ p.asIdeal.zero_mem)
  let _ : Nonempty (X.basicOpen a) := TopologicalSpace.Opens.nonempty_coeSort.mpr
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff a).not.mpr ha0))
  refine ⟨X.basicOpen a,hU.basicOpen a,TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _,?_⟩
  let _ : IsLocalization.Away a Γ(X,X.basicOpen a) := hU.isLocalization_basicOpen a
  let _ : IsLocalizedModule.Away a (M.basicOpenRestrict a) :=
    M.isLocalizedModule_basicOpenRestrict hU a
  let _ : Module.Free (Localization (.powers a)) (LocalizedModule.Away a W) := hFree
  set e := (IsLocalization.algEquiv (Submonoid.powers a)
    (Localization.Away a) Γ(X,X.basicOpen a)).toRingEquiv
  let _ : RingHomInvPair (e : Localization.Away a →+* Γ(X,X.basicOpen a))
      (e.symm : Γ(X,X.basicOpen a) →+* Localization.Away a) :=
    RingHomInvPair.of_ringEquiv e
  let _ : RingHomInvPair (e.symm : Γ(X,X.basicOpen a) →+* Localization.Away a)
      (e : Localization.Away a →+* Γ(X,X.basicOpen a)) :=
    RingHomInvPair.of_ringEquiv e.symm
  apply Module.Free.of_equiv (R := Localization.Away a) (M := LocalizedModule.Away a W)
    (σ := (e : Localization.Away a →+* Γ(X,X.basicOpen a)))
    (σ' := (e.symm : Γ(X,X.basicOpen a) →+* Localization.Away a))
  refine { __ := IsLocalizedModule.iso (Submonoid.powers a) (M.basicOpenRestrict a), map_smul' := ?_ }
  intro r x
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers a) r
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (M.basicOpenRestrict a) s)).1
  simp [e, ← _root_.map_smul, ← smul_assoc]

end
end BiranII.NativeCentralCycleGenericAffineFree
