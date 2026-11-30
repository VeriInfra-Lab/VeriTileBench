import VeriTile.Triton.DSL
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.FusedRouteBias.Rows17
open VeriTile Triton

inductive Flavor
  | simple | optimized

def Flavor.lanes : Flavor → Nat
  | .simple => 8
  | .optimized => 16

def Flavor.rows (flavor : Flavor) : Nat := 17*flavor.lanes

theorem Flavor.lanes_pos (flavor : Flavor) : 0<flavor.lanes := by cases flavor <;> decide

end VeriTile.Triton.FP.FusedRouteBias.Rows17
