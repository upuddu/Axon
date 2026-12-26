import Nodes.RangeModel

namespace Nodes.RangeCover
open Axon.Egypt.Range

def Claim : Prop := target &&& covered = target

theorem proof : Claim := by
  unfold Claim
  decide +kernel

end Nodes.RangeCover
