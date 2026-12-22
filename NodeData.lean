import NodeShape
import BlueprintData

namespace S8Blue.Data
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 64000000

theorem shaped : forest.all (shape 3) = true := by decide +kernel
#print axioms shaped
end S8Blue.Data
