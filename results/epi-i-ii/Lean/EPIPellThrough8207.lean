import EPIPellWindow
import EPIPellH228U13K0
import EPIPellH228U13K1
import EPIPellH228U13K2
import EPIPellH228U13K3
import EPIPellH228U13K4
import EPIPellH226U10K0
import EPIPellH226U10K1
import EPIPellH226U10K2
import EPIPellH226U10K3
import EPIPellH226U10K4

namespace EPI.Roster.Five.Window8207
open EPI.Ten
open EPI.Roster.Five.Window
noncomputable section
set_option autoImplicit false

theorem m8189 : At 8189 :=
  at_of_minors 25896 8189 228 16 13 221 0 (by decide +kernel) (by decide +kernel)
    WindowH228U13.K1.m8189 WindowH228U13.K2.m8189 WindowH228U13.K3.m8189 WindowH228U13.K4.m8189 WindowH228U13.K0.m8189

theorem m8195 : At 8195 :=
  at_of_minors 25915 8195 228 19 13 221 1 (by decide +kernel) (by decide +kernel)
    WindowH228U13.K4.m8195 WindowH228U13.K0.m8195 WindowH228U13.K1.m8195 WindowH228U13.K2.m8195 WindowH228U13.K3.m8195

theorem m8201 : At 8201 :=
  at_of_minors 25934 8201 228 22 13 221 2 (by decide +kernel) (by decide +kernel)
    WindowH228U13.K2.m8201 WindowH228U13.K3.m8201 WindowH228U13.K4.m8201 WindowH228U13.K0.m8201 WindowH228U13.K1.m8201

theorem m8202 : At 8202 :=
  at_of_minors 25937 8202 226 2 10 221 5 (by decide +kernel) (by decide +kernel)
    WindowH226U10.K0.m8202 WindowH226U10.K1.m8202 WindowH226U10.K2.m8202 WindowH226U10.K3.m8202 WindowH226U10.K4.m8202

theorem m8207 : At 8207 :=
  at_of_minors 25953 8207 228 25 13 221 3 (by decide +kernel) (by decide +kernel)
    WindowH228U13.K0.m8207 WindowH228U13.K1.m8207 WindowH228U13.K2.m8207 WindowH228U13.K3.m8207 WindowH228U13.K4.m8207

theorem all : Window.Checked [8189, 8195, 8201, 8202, 8207] := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact m8189
  · exact m8195
  · exact m8201
  · exact m8202
  · exact m8207

theorem certified : EPI.Ten.Verified 8207 :=
  extend 8188 8207 EPI.Ten.certified8188 all (by decide +kernel)

end
end EPI.Roster.Five.Window8207
