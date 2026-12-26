import Sofa.GerverConn

open MovingSofa

namespace Nodes.SofaConnected

/-- Connectedness is essential. An arbitrary intersection of hallways
need not be connected. Cao's proof uses interval bounds on Gerver's path. -/
def Claim : Prop := IsConnected gerversSofa

theorem proof : Claim := Sofa.GP.isConnected_gerversSofa

end Nodes.SofaConnected
