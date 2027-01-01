import EPIPaperIActualOriginalMiddleRosterDegree
import EPIPaperIActualOriginalMiddleRosterDegreeChunk01
import EPIPaperIActualOriginalMiddleRosterDegreeChunk02
import EPIPaperIActualOriginalMiddleRosterDegreeChunk03
import EPIPaperIActualOriginalMiddleRosterDegreeChunk04
import EPIPaperIActualOriginalMiddleRosterDegreeChunk05
import EPIPaperIActualOriginalMiddleRosterDegreeChunk06
import EPIPaperIActualOriginalMiddleRosterDegreeChunk07
import EPIPaperIActualOriginalMiddleRosterDegreeChunk08
import EPIPaperIActualOriginalMiddleRosterDegreeChunk09
import EPIPaperIActualOriginalMiddleRosterDegreeChunk10
import EPIPaperIActualOriginalMiddleSelectedModel

/-! Combine the actual original 8408 row witness, retaining all checked ranks
and adding only its proved scalar degree lower bound. The selected model
comes from this same roster and never from an independent existential choice. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

theorem actual_middle_degree_roster : ActualDegreeRoster 8184 60000 8408 :=
  (ActualDegreeRoster.add (ActualDegreeRoster.add (ActualDegreeRoster.add actual_middle_degree_first_joint actual_middle_degree_chunk_10093) (ActualDegreeRoster.add actual_middle_degree_chunk_14358 (ActualDegreeRoster.add actual_middle_degree_chunk_19435 actual_middle_degree_chunk_24131))) (ActualDegreeRoster.add (ActualDegreeRoster.add actual_middle_degree_chunk_29184 (ActualDegreeRoster.add actual_middle_degree_chunk_34416 actual_middle_degree_chunk_39346)) (ActualDegreeRoster.add actual_middle_degree_chunk_44393 (ActualDegreeRoster.add actual_middle_degree_chunk_49587 actual_middle_degree_chunk_54825))))

end
end EPI.Tail.Middle.One

namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset EPI.Incidence.Marked
open TwoWeights SmoothingWithArcs
open EPI.Mixed
open EPI.Tail.Middle EPI.Tail.Middle.One
open EPI.Moment.Rotation

theorem actual_middle_degree_selected_model (d m : ℕ)
    (h : 8184 ≤ m) (h' : m < 60000) (s : EPI.Tail.Strip d m) :
    ∃ u : Model d m, u.Ranks ∧ residualTests d m u.a u.b ∧
      EPI.Tail.ShortSpan d m u.b ∧ EPI.Period.Clean EPI.Incidence.Marked.w d m u.b ∧
      SlowData (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨u.a,u.b⟩ u.z ∧
      278 ≤ (actualTailResidual d m u.a u.b).1 := by
  obtain ⟨r,L,rfl,rfl,w,p,deg⟩ := actual_middle_degree_roster.selected d m h h h' s
  let u := Finite.model w
  refine ⟨u,u.ranks,p,w.span,EPI.Incidence.Marked.place.short w.span,
    actual_parameters_slow_data u.parameters,?_⟩
  have eq := congrArg EPI.Tail.Class.d (actual_tail_residual_class r.d r.m r.a r.b)
  change (actualTailResidual r.d r.m r.a r.b).1 = (r.d:ℤ)-67*(r.a:ℤ)-6*(r.b:ℤ) at eq
  change 278 ≤ (actualTailResidual r.d r.m r.a r.b).1
  rw [eq]
  exact deg

end
end EPI.Incidence.Coble.ActualTail
