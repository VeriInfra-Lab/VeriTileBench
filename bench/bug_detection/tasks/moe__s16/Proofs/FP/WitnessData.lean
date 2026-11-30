import bench.bug_detection.tasks.moe__s16.Proofs.FP.Prefix
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (xWord singleWord tiny16 big16)
noncomputable section

def inputValue (r : RegionName) (offset : Nat) : FP.Value .bf16 :=
  if r = "x" then xWord offset
  else if r = "gate" then singleWord tiny16 offset
  else if r = "up" then singleWord big16 offset
  else if r = "down" then singleWord downWord offset
  else zero16

def witnessMemory (r : RegionName) (offset : Nat) : Cell Carrier :=
  Cell.mk .bf16 (value16 (inputValue r offset))

def witnessInitial : State Carrier where
  mem := witnessMemory
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun dtype _ _=>defaultValue dtype

theorem witness_sparse : SampleMemory witnessInitial.mem := by
  constructor <;> intro i <;> rfl

def capacity (tokens : Nat) (r : RegionName) : Nat :=
  if r="x" ∨ r="out" then tokens*2048
  else if r="router" then 262144
  else if r="gate" ∨ r="up" ∨ r="down" then 167772160
  else if r="shared_gate" ∨ r="shared_up" ∨ r="shared_down" then 1048576
  else if r="route_index" ∨ r="route_score" ∨ r="route_prob" then tokens*6
  else if r="packed_token" ∨ r="packed_weight" then tokens
  else 0

#axiomsClean witness_sparse
end
end VeriTile.Triton.FP.MoEPacked
