import Nodes.PackingSkyModel

namespace Nodes.PackingGapModel
open Nodes.PackingModel Nodes.PackingSkyModel

/-- At spacing three, successive cells (including the wraparound pair)
conflict and all other pairs are compatible. -/
def cycle : List Cell := [(0,1), (1,0), (3,0), (4,1), (2,3)]

def five : Mask := cycle.contains

end Nodes.PackingGapModel
