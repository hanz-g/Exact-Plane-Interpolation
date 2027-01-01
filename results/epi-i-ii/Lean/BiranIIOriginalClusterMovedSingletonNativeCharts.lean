import BiranIIOriginalClusterOneMovingSingletonVeryGeneral
import BiranIIOriginalMovingDirectionFiniteMarkedChart
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame

/-! Select actual native charts on the very general moved ordinary singleton roster, with the same other proper points and labelled near directions. All integral list ranks and effectivity specialize as in the original strict VG proof. -/
namespace BiranII.OriginalClusterMovedSingletonNativeCharts
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalClusterOneMovingSingletonVeryGeneral
open BiranII.OriginalMovingSingletonPlaneRank
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

theorem actual_original_cluster_moved_singleton_native_charts
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (chosen : I) :
    ∃ t : k,
      let p' := actualOriginalMovingSingletonProper p chosen t
      ∃ (_hp' : Function.Injective p')
        (s' : J → R k) (_hs' : ∀ j, s' j ≠ 0)
        (a' : ∀ _j : J, Fin 2 → actualReesIndex (center p'))
        (e' : ∀ (j : J) (i : Fin 2), Cut (center p') (a' j i) (s' j) ≃+*
          NativeSelectedCutRing (p' (.inr j)) i (s' j))
        (_hKeep' : ∀ j, MvPolynomial.eval (markCoordinate (p' (.inr j))) (s' j) ≠ 0)
        (_hOther' : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s' j ∈ markedIdeal (p' b))
        (_hCoe' : ∀ j i f, e' j i (coefficient (center p') (a' j i) (s' j) f) =
          nativeSelectedCutBaseCoeff (p' (.inr j)) i (s' j) f)
        (_hRatio' : ∀ (j : J) (i : Fin 2), e' j i (includeChart (center p') (a' j i) (s' j)
          (reesChartRatio (center p') (a' j i) (a' j i.rev))) =
          localizedDirectionCoefficient (p' (.inr j)) i (nativeCoeff (p' (.inr j)) i (s' j))
            (EPI.Incidence.Coble.PlaneBlowup.slope (p' (.inr j)) i)),
        t ≠ (p (.inl chosen)).2 ∧
        p' (.inl chosen) = ((p (.inl chosen)).1,t) ∧
        (∀ b, b ≠ .inl chosen → p' b = p b) ∧
        (∀ (n : I → ℕ) (w : J → Orders) (d h : ℕ),
          let F (P : I ⊕ J → k × k) (r : ℕ) :=
            EPI.Endpoint.dimensions P (actualOriginalMovingSingletonOrder n chosen r) o w (d+1)
          2*F p' (h+1) ≤ F p' h + F p' (h+2) + 1 ∧ F p' h ≤ F p h) ∧
        (∀ (n : I → ℕ) (w : J → Orders) (d : ℕ),
          Criteria.EffectiveAt n o w p' d → Criteria.EffectiveAt n o w p d) := by
  classical
  obtain ⟨bad,_hBad,⟨t,ht⟩,hAll⟩ :=
    actual_original_cluster_one_moving_singleton_very_general p hp o chosen
  let p' := actualOriginalMovingSingletonProper p chosen t
  obtain ⟨hT,hp',hMove,hFixed,hConv,hEff⟩ := hAll t ht
  have hChart (j : J) :
      ∃ (s : R k) (a : Fin 2 → actualReesIndex (center p'))
        (e : ∀ i, Cut (center p') (a i) s ≃+* NativeSelectedCutRing (p' (.inr j)) i s),
        s ≠ 0 ∧ MvPolynomial.eval (markCoordinate (p' (.inr j))) s ≠ 0 ∧
        (∀ b : I ⊕ J, b ≠ .inr j → s ∈ markedIdeal (p' b)) ∧
        (∀ i f, e i (coefficient (center p') (a i) s f) =
          nativeSelectedCutBaseCoeff (p' (.inr j)) i s f) ∧
        (∀ i, e i (includeChart (center p') (a i) s
          (reesChartRatio (center p') (a i) (a i.rev))) =
          localizedDirectionCoefficient (p' (.inr j)) i (nativeCoeff (p' (.inr j)) i s)
            (EPI.Incidence.Coble.PlaneBlowup.slope (p' (.inr j)) i)) := by
    obtain ⟨s,hs,hKeep,hOther,a,e,_hGen,hCoe,hRatio⟩ :=
      actual_original_finite_ordered_marked_separator_charts_with_other_ideals p' hp' (.inr j)
    exact ⟨s,a,e,hs,hKeep,hOther,hCoe,hRatio⟩
  choose s' a' e' h using hChart
  have hs' (j : J) : s' j ≠ 0 := (h j).1
  have hKeep' (j : J) : MvPolynomial.eval (markCoordinate (p' (.inr j))) (s' j) ≠ 0 :=
    (h j).2.1
  have hOther' (j : J) (b : I ⊕ J) (hb : b ≠ .inr j) :
      s' j ∈ markedIdeal (p' b) := (h j).2.2.1 b hb
  have hCoe' (j : J) (i : Fin 2) (f : R k) :
      e' j i (coefficient (center p') (a' j i) (s' j) f) =
        nativeSelectedCutBaseCoeff (p' (.inr j)) i (s' j) f := (h j).2.2.2.1 i f
  have hRatio' (j : J) (i : Fin 2) :
      e' j i (includeChart (center p') (a' j i) (s' j)
        (reesChartRatio (center p') (a' j i) (a' j i.rev))) =
        localizedDirectionCoefficient (p' (.inr j)) i (nativeCoeff (p' (.inr j)) i (s' j))
          (EPI.Incidence.Coble.PlaneBlowup.slope (p' (.inr j)) i) :=
    (h j).2.2.2.2 i
  exact ⟨t,hp',s',hs',a',e',hKeep',hOther',hCoe',hRatio',hT,hMove,hFixed,hConv,hEff⟩

end
end BiranII.OriginalClusterMovedSingletonNativeCharts
