import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def widthCandidate13 (rows : Nat) : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = tl.load($(candidate_vindex_ptr) + r13_z, dtype=tl.bfloat16)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(candidate_vto_copy_3_ptr) + r13_z, r13_value)
  }

theorem widthCandidate13_exact : widthCandidate13 1536=stageCandidate13 := rfl

def runCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_3" ∨ rows ≤ i) :
    (runCandidate13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate13]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_3" _ _ r i outside

#axiomsClean frameCandidate13

def widthCandidate14 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r14_z / $(2048)) % $(1536)) * $(2048)) + (r14_z % $(2048))), dtype=tl.float32) * tl.load($(candidate_vto_copy_3_ptr) + ((r14_z / $(2048)) % $(1536)), dtype=tl.float32))
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(candidate_vmul_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 3145728=stageCandidate14 := rfl

def runCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul" ∨ rows ≤ i) :
    (runCandidate14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate14]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul" _ _ r i outside

#axiomsClean frameCandidate14

def widthCandidate16 (rows : Nat) : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = tl.load($(candidate_vscatter_add_ptr) + ((((r16_z / $(2048)) % $(256)) * $(2048)) + (r16_z % $(2048))), dtype=tl.float32)
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(candidate_vto_copy_4_ptr) + r16_z, r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 524288=stageCandidate16 := rfl

def runCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_4" ∨ rows ≤ i) :
    (runCandidate16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate16]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_4" _ _ r i outside

#axiomsClean frameCandidate16

def widthCandidate17 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vto_copy_4_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate17_exact : widthCandidate17 524288=stageCandidate17 := rfl

def runCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate17]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean frameCandidate17

end
end VeriTile.Triton.FP.PermuteProbabilityPair
