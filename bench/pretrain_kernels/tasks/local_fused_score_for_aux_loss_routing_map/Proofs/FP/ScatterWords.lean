import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.FusedRouteBiasAuxMapSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.RouterScratch (readIndex address_bound)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


abbrev SelectedIndex := Fin 32768→Int

def selects (indices : SelectedIndex) (j lane : Nat) : Bool :=
  indices ⟨readIndex 128 256 j lane,address_bound j lane⟩ == (j%128 : Nat)

def picked (indices : SelectedIndex) (j : Nat) : Nat→Bool
  | 0 => Bool.false
  | k+1 => if selects indices j k then Bool.true else picked indices j k

theorem picked_next (indices : SelectedIndex) (j k : Nat) :
    picked indices j (k+1) = (if selects indices j k then Bool.true else picked indices j k) := rfl

def selectionWord (chosen : Bool) : Int := if chosen then 1 else 0

theorem selectionWord_picked (indices : SelectedIndex) (j k : Nat) :
    selectionWord (picked indices j (k+1)) =
      (if selects indices j k then 1 else selectionWord (picked indices j k)) := by
  rw [picked_next]
  split <;> rfl

theorem selectionWord_not_zero (chosen : Bool) :
    (selectionWord chosen != 0)=chosen := by cases chosen <;> rfl

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
