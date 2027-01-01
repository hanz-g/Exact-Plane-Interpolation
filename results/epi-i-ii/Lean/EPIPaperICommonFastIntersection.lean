import EPIPaperICommonLinkWithoutVanishing

/-! Only the smallest-intersection consequence of the general-fast hypothesis is needed. -/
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

variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]


variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)


section
variable {M : Type*} [AddCommGroup M] [Module K M]

theorem rank_from_meeting (L U : Submodule K M) [Module.Finite K L] {ef : ℤ}
    (h : (finrank K (L ⊓ U : Submodule K M):ℤ) ≤ max 0 ((finrank K L:ℤ)-ef)) :
    min (finrank K L:ℤ) ef ≤ finrank K (L.map U.mkQ) := by
  let r := U.mkQ.comp L.subtype
  have x : (LinearMap.ker r).map L.subtype ≤ L ⊓ U := by
    rintro _ ⟨y,h,rfl⟩
    exact ⟨y.property,(Submodule.Quotient.mk_eq_zero U).mp h⟩
  have d := Submodule.finrank_mono x
  rw [← (Submodule.equivMapOfInjective _ L.subtype_injective _).finrank_eq] at d
  have e := r.finrank_range_add_finrank_ker
  rw [show LinearMap.range r = L.map U.mkQ by
    unfold r
    rw [LinearMap.range_comp,Submodule.range_subtype]] at e
  omega

end

abbrev OnFast (C : Realized K (strict v fast)) (T : Div) :=
  Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj (strict v T),⊤)

def MeetsFixed (D T : Div) (q p a c : ℕ) (ef : ℤ) : Prop :=
  ∀ L : Submodule K (OnFast C T), Module.Finite K L →
    ∃ R : C.rows, profileSize i C G D R q p a c (a-1) = 0 ∧
      (finrank K (L ⊓ (F.charts (C.cls R) D T).subspace R q p a c : Submodule K _) : ℤ)
        ≤ max 0 ((finrank K L : ℤ)-ef)

def RanksFixed (D T : Div) (q p a c : ℕ) (ef : ℤ) : Prop :=
  ∀ L : Submodule K (OnFast C T), Module.Finite K L →
    ∃ R : C.rows, profileSize i C G D R q p a c (a-1) = 0 ∧
      min (finrank K L:ℤ) ef ≤
        finrank K (L.map ((F.charts (C.cls R) D T).subspace R q p a c).mkQ)

omit [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme] in
theorem MeetsFixed.ranks {ef : ℤ} (h : MeetsFixed F D T q p a c ef) :
    RanksFixed F D T q p a c ef := by
  intro L l
  obtain ⟨R,d,m⟩ := h L l
  exact ⟨R,d,rank_from_meeting _ _ m⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
