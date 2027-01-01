import EPIPaperICommonSymmetricAutomaticIndex
import EPIPaperICommonSymmetricDeformingPairs

/-! Preserve the moving zero along every direction in a fixed pole presentation -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel

section
/-! Every direction in the fixed pole presentation preserves the two tests generically -/
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
variable (p : Spec (.of K) ⟶ X)
  (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  [hl : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.E]
  (u v : M.obj ⟶ T)


theorem general_matching (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (s : separatedJets E u (p.ker^3) o.ker) (a : coveredPair E u (p.ker^3) o.ker) :
    ∀ᶠ t : K in cofinite, separatedJets E (slide v u t) (p.ker^3) o.ker ∧
      coveredPair E (slide v u t) (p.ker^3) o.ker := by
  let I := p.ker^3
  let J := o.ker
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have r := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (E.E ⊗ J.sheaf) :=
    (lineOnTwist ⟨E.E,hl⟩ r).property
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M.obj ⊗ J.sheaf) :=
    (lineOnTwist M r).property
  exact deform_pairs K J r I E u v (matching_index (M:=M) o p E h hp g d) s a
end

section
/-! The four ranks and one good member suffice, with no reference to a matching construction -/
theorem arrows_of_moving (q : V ⟶ W) {x : X} (hx : x ∈ J.support)
    (f : J.comap I.subschemeι = ⊤)
    (k : movingZeroRanks K I J q) (n : containsGood K I J q)
    (a : saturatedSections (V ⊗ J.sheaf)) :
    twoArrows K P I q := by
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let A := kernelAt K I J q
  let d := (restrictSections (K:=K) J.subschemeι (V ⊗ J.sheaf)).comp A.subtype
  have b (s : A) : projectedZero I q ((includeIdeal V J).app ⊤ s.val) :=
    (marked_mem I q _).mp ((kernel_mem I q _).mp s.property)
  obtain ⟨z,w⟩ := n
  obtain ⟨L,S⟩ := a z.val w
  exact two_of_member P hx I q f (B:=A) (by rw [show finrank K A = 2 from k.2.1];decide)
    d k.2.2.2.1 (fun y => ⟨y.val,b y,rfl⟩) z z.val (b z) rfl L S
end

section
/-! The four ranks and a general zero-free member on the actual pullback extension, in all directions -/
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
variable (p : Spec (.of K) ⟶ X)
  (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  [hl : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.E]
  (u v : M.obj ⟶ T)


/-- The statements of (6.3) and zero-freeness on this row, independently of a presentation. -/
structure MovingAt (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I J : X.IdealSheafData) (q : V ⟶ W) : Prop where
  ranks : movingZeroRanks K I J q
  nonempty : containsGood K I J q
  general : genericMember K I J q

omit [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.E] in
theorem moving_of_pair [Infinite K]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (s : separatedJets E u (p.ker^3) o.ker) (a : coveredPair E u (p.ker^3) o.ker) :
    MovingAt K (p.ker^3) o.ker (E.along u).p := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  have r := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
  let R := E.along u
  have c : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short
      (Scheme.Modules.isFiniteLocallyFree X).prop_unit ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
  have i := injective_of_separated (K:=K) r (p.ker^3) E u s
  have z := test_from_twist r (p.ker^3) R.p c i
  obtain ⟨C,t⟩ := point_power_degree p hp 3
  have l := (ranks_iff_double (M:=M) R _ o h d g C t).mpr z
  have f := contains_of_pair (K:=K) r _ E u a
  exact ⟨l,f,one_good_suffices (M:=M) R _ o h l f⟩

theorem moving_on_line [Infinite K]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (s : separatedJets E u (p.ker^3) o.ker) (a : coveredPair E u (p.ker^3) o.ker) :
    ∀ᶠ t : K in cofinite, MovingAt K (p.ker^3) o.ker (E.along (slide v u t)).p := by
  filter_upwards [general_matching (M:=M) o p E u v h hp g d s a] with t e
  exact moving_of_pair (M:=M) o p E _ h hp g d e.1 e.2
end

section
/-! The two projections detect a twisted fibre wherever the pole inclusion is invertible -/
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)


include P in
theorem pair_fibre_zero (h : IsIso ((Scheme.Modules.pullback g).map D.i))
    (s : Γ((D.along b).E ⊗ J.sheaf,⊤))
    (f : g.pullbackSectionsLE (D.E ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge (readPair D b J s).1 = 0)
    (r : g.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge (readPair D b J s).2 = 0) :
    g.pullbackSectionsLE ((D.along b).E ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge s = 0 := by
  let _ := twist_equiv P
  let G := tensorRight J.sheaf ⋙ Scheme.Modules.pullback g
  let R := D.along b
  have i : IsIso (G.map D.i) := by
    change IsIso ((Scheme.Modules.pullback g).map (D.i ▷ J.sheaf))
    rw [Functor.Monoidal.map_whiskerRight]
    infer_instance
  have p : G.map R.i ≫ G.map (first D b) = G.map D.i :=
    (G.map_comp R.i (first D b)).symm.trans (congrArg G.map (D.into_fst b))
  have a : Mono (G.map R.i) := mono_of_mono_fac p
  have ex := R.short.exact.map_of_epi_of_preservesCokernel G R.short.epi_g inferInstance
  have e := ex.map_of_mono_of_preservesKernel (sectionsFunctor (⊤ : Y.Opens)) a inferInstance
  let x := g.pullbackSectionsLE (R.E ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge s
  have z : (G.map R.p).app ⊤ x = 0 :=
    (g.pullbackSectionsLE_naturality _ ⊤ ⊤ g.preimage_top.ge (R.p ▷ J.sheaf) s).trans r
  have y : (G.map (first D b)).app ⊤ x = 0 :=
    (g.pullbackSectionsLE_naturality _ ⊤ ⊤ g.preimage_top.ge (first D b ▷ J.sheaf) s).trans f
  obtain ⟨w,l⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e x).mp z
  change (G.map R.i).app ⊤ w = x at l
  have j : (G.map D.i).app ⊤ w = 0 := by
    rw [← p,Hom.comp_app]
    exact (congrArg ((G.map (first D b)).app ⊤) l).trans y
  have k : w = 0 := (ConcreteCategory.bijective_of_isIso ((G.map D.i).app ⊤)).injective
    (j.trans (map_zero _).symm)
  exact l.symm.trans ((congrArg ((G.map R.i).app ⊤) k).trans (map_zero _))
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
