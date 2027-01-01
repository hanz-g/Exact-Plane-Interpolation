import BiranIINativeOfficialOrdinaryMarkedSignedChart
import BiranIINativeEtaleMarkedExceptionalMinusOne

/-! Expose the smooth relative curve structure of the actual marked
exceptional fibre. The previous signed minus-one result already
constructs this same P¹ fibre but its public output only retained
cohomology and the Cartesian square. This is the geometric input
for restricting actual second centre to the first exceptional. -/
namespace BiranII.NativeOfficialOrdinaryMarkedExceptionalCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open BiranII.NativeOfficialOrdinaryMarkedSignedChart
open BiranII.NativeEtaleMarkedExceptionalMinusOne
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_exceptional_curve
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    ∃ (R : Scheme.{u}) (r : R ⟶ X) (r₀ : R ⟶ Spec (CommRingCat.of k)),
      IsPullback r r₀ β (m j) ∧ IsClosedImmersion r ∧ r.ker = (m j).ker.comap β ∧
      SmoothOfRelativeDimension 1 r₀ := by
  classical
  intro I X β
  obtain ⟨A,alg,v,ρ,coord,_hOpen,hρ,hKer,hEt,l,_hL,HC,_hCart,_hTw,_hClass⟩ :=
    actual_native_official_ordinary_marked_signed_chart π m hbase distinct j
  let _ : Algebra k A := alg
  let J := RingHom.ker ρ.toRingHom
  let S := A ⧸ J
  obtain ⟨r,hPB,_hZero,e,he⟩ :=
    actual_native_etale_marked_exceptional_minus_one coord ρ hKer hEt
  let P := projectiveLine S
  let πP := P ↘ Spec (CommRingCat.of S)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let iR : P ⟶ X := r ≫ l
  let r₀ : P ⟶ Spec (CommRingCat.of k) := πP ≫ e.inv
  have hpaste : IsPullback iR πP β (q ≫ v) := hPB.paste_horiz HC.flip
  have hq : e.hom ≫ (q ≫ v) = m j :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ v) he).trans hρ)
  have H : IsPullback iR r₀ β (m j) := by
    refine hpaste.of_iso' (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [r₀]
    · simp
    · simpa only [Iso.refl_hom,Category.comp_id] using hq
  let _ : IsClosedImmersion (m j) :=
    isClosedImmersion_of_comp_eq_id π (m j) (hbase j)
  let _ : IsClosedImmersion iR :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance
  have hk : iR.ker = (m j).ker.comap β := ker_eq_comap_of_isPullback (m j) H
  have hSmooth : SmoothOfRelativeDimension 1 r₀ :=
    inferInstanceAs (SmoothOfRelativeDimension (1+0) (πP ≫ e.inv))
  exact ⟨P,iR,r₀,H,inferInstance,hk,hSmooth⟩

end
end BiranII.NativeOfficialOrdinaryMarkedExceptionalCurve
