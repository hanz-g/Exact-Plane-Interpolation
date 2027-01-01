import BiranIINativeOriginalFlatCurveDegree
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Actual degree at an arbitrary field-valued point is the
native degree at its literal residue prime, for the SAME
proper family and SAME invertible sheaf. The literal residue
field map factors the original point, and the actual Cartesian
pasting gives the field extension of the actual residue fibre.
No flatness, smoothness or integral fibre is assumed here. -/
namespace BiranII.NativeFieldPointFibreDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open BiranII.NativeOriginalFlatCurveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_field_point_fibre_degree
    {R K : Type u} [CommRing R] [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (φ : R →+* K) (L : InvertibleSheaf X) :
    let r := X ↘ Spec (.of R)
    let p : PrimeSpectrum R := ⟨RingHom.ker φ,RingHom.ker_isPrime φ⟩
    let b := Spec.map (CommRingCat.ofHom φ)
    let D := pullback r b
    let j := pullback.fst r b
    letI : D.Over (Spec (.of K)) := ⟨pullback.snd r b⟩
    ((InvertibleSheaf.pullback j).obj L).eulerDegree K =
      originalFibreDegree (R := R) (X := X) L p := by
  classical
  intro r p b D j
  let rD := pullback.snd r b
  let _ : D.Over (Spec (.of K)) := ⟨rD⟩
  let _ : p.asIdeal.IsPrime := p.isPrime
  have hKer : p.asIdeal ≤ RingHom.ker φ := le_rfl
  have hUnits : p.asIdeal.primeCompl ≤ (IsUnit.submonoid K).comap φ := by
    intro x hx
    change x ∉ RingHom.ker φ at hx
    change IsUnit (φ x)
    exact isUnit_iff_ne_zero.mpr (fun h => hx (RingHom.mem_ker.mpr h))
  let ψ : p.asIdeal.ResidueField →+* K :=
    Ideal.ResidueField.lift p.asIdeal φ hKer hUnits
  let _ : Algebra p.asIdeal.ResidueField K := ψ.toAlgebra
  let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let c := Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField K))
  have hRing : (algebraMap p.asIdeal.ResidueField K).comp
      (algebraMap R p.asIdeal.ResidueField) = φ := by
    ext x
    change ψ (algebraMap R p.asIdeal.ResidueField x) = φ x
    exact Ideal.ResidueField.lift_algebraMap p.asIdeal φ hKer hUnits x
  have hMorph :
      CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField) ≫
      CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField K) =
      CommRingCat.ofHom φ := CommRingCat.hom_ext hRing
  have hFact : c ≫ a = b := by
    change Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) =
      Spec.map (CommRingCat.ofHom φ)
    rw [← Spec.map_comp,hMorph]
  let C := pullback r a
  let jC := pullback.fst r a
  let rC := pullback.snd r a
  let _ : C.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨rC⟩
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (.of R)))
  let _ : IsProper rC := inferInstanceAs (IsProper (pullback.snd r a))
  let _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace rC
  let _ : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated rC
  have H : IsPullback jC rC r a := IsPullback.of_hasPullback r a
  have hComm : j ≫ r = (rD ≫ c) ≫ a := by
    rw [Category.assoc,hFact]
    exact pullback.condition
  let m : D ⟶ C := H.lift j (rD ≫ c) hComm
  have hmJ : m ≫ jC = j := H.lift_fst _ _ _
  have hmR : m ≫ rC = rD ≫ c := H.lift_snd _ _ _
  have hOuter : IsPullback (m ≫ jC) rD r (c ≫ a) := by
    rw [hmJ,hFact]
    exact IsPullback.of_hasPullback r b
  have hField : IsPullback m rD rC c := hOuter.of_right hmR H
  let LC := (InvertibleSheaf.pullback jC).obj L
  let LD := (InvertibleSheaf.pullback j).obj L
  let M := (InvertibleSheaf.pullback m).obj LC
  let e : M.obj ≅ LD.obj :=
    (Scheme.Modules.pullbackComp m jC).app L.obj ≪≫
      eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj L.obj) hmJ)
  have hDeg : M.eulerDegree K = LC.eulerDegree p.asIdeal.ResidueField :=
    InvertibleSheaf.eulerDegree_pullback hField LC
  have hEq : M.eulerDegree K = LD.eulerDegree K :=
    InvertibleSheaf.eulerDegree_congr K e
  exact hEq.symm.trans hDeg

end
end BiranII.NativeFieldPointFibreDegree
