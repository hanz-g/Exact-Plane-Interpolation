import EPI.FiveData.Below.Chunk1X1
import EPI.FiveData.Below.Chunk4X2
import EPI.FiveData.Below.Chunk4X3
import EPI.FiveData.Below.Chunk1X4
import EPI.FiveData.Below.Chunk7X4
import EPI.FiveData.Below.Chunk1X5
import EPI.FiveData.Below.Chunk7X5
import EPI.FiveData.Below.Chunk13X5
import EPI.FiveData.Below.Chunk4X6
import EPI.FiveData.Below.Chunk10X6
import EPI.FiveData.Below.Chunk16X6
import EPI.FiveData.Below.Chunk6X7
import EPI.FiveData.Below.Chunk12X7
import EPI.FiveData.Below.Chunk5X8
import EPI.FiveData.Below.Chunk1X9
import EPI.FiveData.Below.Chunk7X9

namespace EPI.Roster.Five.Below
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem through8183 : Complete 8183 :=
  complete (X:=12) (R:=35) (Verified.append Chunk7X9.verified (Verified.append Chunk1X9.verified (Verified.append Chunk5X8.verified (Verified.append Chunk12X7.verified (Verified.append Chunk6X7.verified (Verified.append Chunk16X6.verified (Verified.append Chunk10X6.verified (Verified.append Chunk4X6.verified (Verified.append Chunk13X5.verified (Verified.append Chunk7X5.verified (Verified.append Chunk1X5.verified (Verified.append Chunk7X4.verified (Verified.append Chunk1X4.verified (Verified.append Chunk4X3.verified (Verified.append Chunk4X2.verified (Verified.append Chunk1X1.verified Verified.nil))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end
end EPI.Roster.Five.Below
