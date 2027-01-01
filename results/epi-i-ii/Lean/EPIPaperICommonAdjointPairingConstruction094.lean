import EPIPaperICommonAdjointPairingLift094

/-! II 10.2 and 10.4. Build a pairing nonzero at the two distinguished ends. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

section
/-! Paper II, Lemmas 10.2 and 10.4. Detect nonzero maps after projection to the quotient. -/
variable [IsIntegral X] {W : LineBundleClass X} (H : Polarization K W)

include H in
theorem negative_hom (M N : InvertibleSheaf X)
    (neg : H.deg (Additive.ofMul (mk N * (mk M)⁻¹)) < 0) :
    Subsingleton (M.obj ⟶ N.obj) := by
  refine subsingleton_of_forall_eq 0 fun u => ?_
  by_contra h
  obtain ⟨c,e⟩ := actual_zeros M N u h
  rw [← e] at neg
  exact neg.not_ge (le_of_lt (H.pos _ (Scheme.ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses c)
    (fun t => (ne_of_lt neg) (by rw [t,map_zero]))))

omit [IsIntegral X] in
theorem detects_quotient {A B V : X.Modules} (D : ExtRow A B)
    (h : Subsingleton (V ⟶ A)) (f : V ⟶ D.E) (n : f ≠ 0) : f ≫ D.p ≠ 0 := by
  intro z
  obtain ⟨g,hg⟩ := D.short.exact.lift' _ z
  exact n (hg.symm.trans (by rw [h.elim g 0,zero_comp]))
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Nonzero pairing of two extensions with prescribed end lines. -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  {W : LineBundleClass X} (H : Polarization K W)
  (U C A B : InvertibleSheaf X) (P : ExtRow U.obj C.obj) (Q : ExtRow A.obj B.obj)
  (hU : mk U = 1) (hB : (mk B)⁻¹ = W) (hA : (mk A)⁻¹ = W * mk C)

include H hU hB hA in
theorem adjoint_pairing (van : betti K W 1 = 0)
    (gap : betti K (W * (mk C)⁻¹) 1 < betti K (W * mk C) 0) :
    ∃ a : P.E ⟶ (dualLineRow A B Q).E, (P.i ≫ a) ≫ (dualLineRow A B Q).p ≠ 0 := by
  have lo := twisted_lower A B Q U
    (K:=K) (by rw [hU,mul_one,hB]; exact van)
  have hi := twisted_upper A B Q C
    (K:=K) (by rw [mul_inv,hA,mul_inv_cancel_right]; exact van)
  rw [hU,mul_one,hA] at lo
  rw [mul_inv,hB] at hi
  have v := row_bundle Q (line_bundle A) (line_bundle B)
  have := dual_finite A B Q C
  have fin := finite_cohomology_of_isProper K (functional (Q.E ⊗ C.obj)) 1
  obtain ⟨a,ha⟩ := @tensor_dual_lift X K _ _ U C P Q.E v fin
    (lt_of_le_of_lt hi (lt_of_lt_of_le gap lo))
  refine ⟨a,detects_quotient _ ?_ _ ha⟩
  apply negative_hom H U B.dual
  rw [hU,inv_one,mul_one,← LineBundleClass.inv_mk,hB]
  exact H.negative
end

section
/-! Paper II, Lemmas 10.2 and 10.4. A nonzero section detects equality between maps of lines. -/
variable [IsIntegral X] (M N : InvertibleSheaf X)

theorem line_monomorphism (f : M.obj ⟶ N.obj) (n : f ≠ 0) : Mono f := by
  let T := tensorRight N.dual.obj
  have : T.Faithful := inferInstanceAs N.tensorRightDualEquivalence.functor.Faithful
  have t := (M.tensorProduct N.dual).mono_of_ne_zero_to_unit _
    ((M.twistedToUnit_eq_zero_iff N f).not.mpr n)
  rw [InvertibleSheaf.twistedToUnit_def] at t
  have u : Mono (T.map f ≫ N.evaluationDualIso.hom) := by
    simpa only [Iso.inv_hom_id_assoc] using! mono_comp (M.tensorProductObjIso N.dual).inv
      ((M.tensorProductObjIso N.dual).hom ≫ (f ▷ N.dual.obj) ≫ N.evaluationDualIso.hom)
  have : Mono (T.map f) := mono_of_mono (T.map f) N.evaluationDualIso.hom
  exact T.mono_of_mono_map this

theorem cancel_line {V : X.Modules} (s : V ⟶ M.obj) (ns : s ≠ 0)
    (f g : M.obj ⟶ N.obj) (e : s ≫ f = s ≫ g) : f = g := by
  by_contra n
  have := line_monomorphism M N (f-g) (sub_ne_zero.mpr n)
  exact ns ((cancel_mono (f-g)).mp (by rw [Preadditive.comp_sub,e,sub_self,zero_comp]))
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Two actions of a section on its own line coincide. -/
variable {V U R : X.Modules}

def scalarLeft (s : 𝟙_ X.Modules ⟶ R) (M : X.Modules) : M ⟶ R ⊗ M :=
  (λ_ M).inv ≫ s ▷ M

def scalarRight (v : 𝟙_ X.Modules ⟶ V) (N : X.Modules) : N ⟶ N ⊗ V :=
  (ρ_ N).inv ≫ N ◁ v

theorem scalar_natural (s : 𝟙_ X.Modules ⟶ R) (f : V ⟶ U) :
    f ≫ scalarLeft s U = scalarLeft s V ≫ R ◁ f := by
  unfold scalarLeft
  rw [← Category.assoc,leftUnitor_inv_naturality,Category.assoc,whisker_exchange,Category.assoc]

theorem scalar_right (v : 𝟙_ X.Modules ⟶ V) (p : V ⟶ U) (N : X.Modules) :
    scalarRight v N ≫ N ◁ p = scalarRight (v ≫ p) N := by
  rw [scalarRight,scalarRight,Category.assoc,whiskerLeft_comp]

theorem scalar_pair (s : 𝟙_ X.Modules ⟶ R) (v : 𝟙_ X.Modules ⟶ V) :
    v ≫ scalarLeft s V = s ≫ scalarRight v R := by
  have e : (λ_ (𝟙_ X.Modules)) = (ρ_ (𝟙_ X.Modules)) := Iso.ext unitors_equal
  unfold scalarLeft scalarRight
  rw [← Category.assoc,← Category.assoc s,leftUnitor_inv_naturality,
    rightUnitor_inv_naturality,e,Category.assoc,Category.assoc,whisker_exchange]

theorem scalar_line [IsIntegral X] (T : InvertibleSheaf X)
    (s : 𝟙_ X.Modules ⟶ T.obj) (n : s ≠ 0) :
    scalarLeft s T.obj = scalarRight s T.obj :=
  cancel_line T (T ⊗ T) s n _ _ (scalar_pair s s)
end

end
end EPI.Incidence.Adjoint
