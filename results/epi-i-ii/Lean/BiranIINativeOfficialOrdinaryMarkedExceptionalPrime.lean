import BiranIINativeOfficialOrdinaryMarkedExceptionalCurve
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic

/-! Retain the actual projective-line identification in the marked
exceptional-curve proof. The same actual rational mark and native étale
chart give the integral effective Cartier exceptional subscheme and its
unique codimension-one point; those are the Picard excision inputs
not previously recorded by the smooth-curve theorem. -/
namespace BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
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


theorem actual_native_official_ordinary_marked_exceptional_prime
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let E := (m j).ker.comap β
    ∃ (A : CommRingCat.{u}) (alg : Algebra k A),
      let _ : Algebra k A := alg
      ∃ (v : Spec A ⟶ Y) (ρ : A →ₐ[k] k),
        IsOpenImmersion v ∧ Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ v = m j ∧
        let J := RingHom.ker ρ.toRingHom
        let S := A ⧸ J
        ∃ (eQ : S ≃+* k) (eS : Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of S)),
          eQ.toRingHom.comp (Ideal.Quotient.mk J) = ρ.toRingHom ∧
          eS.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
            Spec.map (CommRingCat.ofHom ρ.toRingHom) ∧
          ∃ e : projectiveLine S ≅ E.subscheme,
            IsPullback (e.hom ≫ E.subschemeι)
              ((projectiveLine S ↘ Spec (CommRingCat.of S)) ≫ eS.inv) β (m j) ∧
            E.IsEffectiveCartier ∧ IsIntegral E.subscheme ∧
            ∃ η : CodimensionOnePoint X,
              E = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
              (∀ ξ : CodimensionOnePoint X, (ξ : X) ∈ E.support ↔ ξ = η) := by
  classical
  intro I X β E
  obtain ⟨A,alg,v,ρ,coord,hOpen,hρ,hKer,hEt,l,_hL,HC,hCart,_hTw,_hClass⟩ :=
    actual_native_official_ordinary_marked_signed_chart π m hbase distinct j
  let _ : Algebra k A := alg
  let J := RingHom.ker ρ.toRingHom
  let S := A ⧸ J
  obtain ⟨r,hPB,_hZero,eS,he⟩ :=
    actual_native_etale_marked_exceptional_minus_one coord ρ hKer hEt
  have hSurj : Function.Surjective ρ.toRingHom := by
    intro c
    refine ⟨algebraMap k A c,?_⟩
    simp
  let eQ : S ≃+* k := ρ.toRingHom.quotientKerEquivOfSurjective hSurj
  have hComp : eQ.toRingHom.comp (Ideal.Quotient.mk J) = ρ.toRingHom :=
    RingHom.ext (fun x => RingHom.quotientKerEquivOfSurjective_apply_mk hSurj x)
  refine ⟨A,alg,v,ρ,hOpen,hρ,eQ,eS,hComp,he,?_⟩
  let P := projectiveLine S
  let πP := P ↘ Spec (CommRingCat.of S)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let iR : P ⟶ X := r ≫ l
  let r₀ : P ⟶ Spec (CommRingCat.of k) := πP ≫ eS.inv
  have hpaste : IsPullback iR πP β (q ≫ v) := hPB.paste_horiz HC.flip
  have hq : eS.hom ≫ (q ≫ v) = m j :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ v) he).trans hρ)
  have H : IsPullback iR r₀ β (m j) := by
    refine hpaste.of_iso' (Iso.refl _) (Iso.refl _) eS (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [r₀]
    · simp
    · simpa only [Iso.refl_hom,Category.comp_id] using hq
  let _ : IsClosedImmersion (m j) :=
    isClosedImmersion_of_comp_eq_id π (m j) (hbase j)
  let _ : IsClosedImmersion iR :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance
  have hk : iR.ker = E := ker_eq_comap_of_isPullback (m j) H
  let jE : E.subscheme ⟶ X := E.subschemeι
  have hk' : iR.ker = jE.ker := hk.trans E.ker_subschemeι.symm
  let t : P ⟶ E.subscheme := IsClosedImmersion.lift jE iR hk'.ge
  have ht : t ≫ jE = iR := IsClosedImmersion.lift_fac jE iR hk'.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq iR jE t ht hk'
  let _ : IsDomain S := Function.Injective.isDomain eQ.toRingHom eQ.injective
  let _ : IsIntegral P := inferInstanceAs (IsIntegral (projectiveLine S))
  have hInt : IsIntegral E.subscheme := IsIntegral.of_isIso t
  let _ : IsIntegral E.subscheme := hInt
  have hE : E.IsEffectiveCartier := hCart j
  refine ⟨asIso t,?_,hE,hInt,?_⟩
  · change IsPullback (t ≫ jE) r₀ β (m j)
    rw [ht]
    exact H
  · let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
    let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
    let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
    let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian β
    let η : CodimensionOnePoint X :=
      ⟨E.subschemeι (genericPoint E.subscheme),hE.coheight_subschemeι_genericPoint⟩
    refine ⟨η,E.vanishingIdeal_closure_subschemeι_genericPoint.symm,?_⟩
    intro ξ
    exact (hE.mem_support_iff_eq_subschemeι_genericPoint ξ.property).trans
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end
end BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
