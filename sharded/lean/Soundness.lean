/-
# Soundness

Root module. Importing `Soundness` must pull in the headline theorems (the sharded model
and its private-formula variant), so that `import Soundness` and a bare `lake build` both
compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Soundness.V4.Model.Theorem
import Soundness.V4.Private.Theorem
