import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

def countAddress (z : Nat) (count : Int) :=
  readIndex 128 256 z (integralMod (α := Unit) .int count 4294967296).toNat

theorem count_bound (z : Nat) (count : Int) : countAddress z count<32768 :=
  address_bound z (integralMod (α := Unit) .int count 4294967296).toNat

structure TailReady {α : Type} (n : Nat) (rankNames : RankNames) (names : CutNames)
    (s : State α) (count : Values α .int [n]) : Prop where
  z : s.regs .nat [n] rankNames.z=some (fun i=>i.1.val)
  count : s.regs .int [n] names.count=some count

end
end VeriTile.Triton.FP.RouterScratch
