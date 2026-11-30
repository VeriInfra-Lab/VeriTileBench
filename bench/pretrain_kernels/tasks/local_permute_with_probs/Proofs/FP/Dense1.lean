import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(candidate_vsort_index_ptr) + r9_z, dtype=tl.int64) % tl.full([], $(256), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vremainder_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 1536=stageCandidate9 := rfl

def runCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vremainder" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vremainder" _ _ r i outside

#axiomsClean frameCandidate9

def widthCandidate10 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = tl.load($(candidate_vto_copy_ptr) + ((((tl.load($(candidate_vsort_index_ptr) + r10_z, dtype=tl.int64) % $(256)) % $(256)) * $(128)) + (((tl.load($(candidate_vsort_index_ptr) + r10_z, dtype=tl.int64) / $(256)) % $(128)) % $(128))), dtype=tl.bfloat16)
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(candidate_vindex_ptr) + r10_z, r10_value)
  }

theorem widthCandidate10_exact : widthCandidate10 1536=stageCandidate10 := rfl

def runCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vindex" ∨ rows ≤ i) :
    (runCandidate10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate10]
  exact DenseRoundtrip.dense_frame rows "candidate_vindex" _ _ r i outside

#axiomsClean frameCandidate10

def widthCandidate11 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_select_ptr : RegionName := "candidate_vindex_select"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.load($(candidate_vto_copy_1_ptr) + (((tl.load($(candidate_vremainder_ptr) + ((r11_z / $(2048)) % $(1536)), dtype=tl.int64) % $(256)) * $(2048)) + (r11_z % $(2048))), dtype=tl.bfloat16)
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vindex_select_ptr) + r11_z, r11_value)
  }

theorem widthCandidate11_exact : widthCandidate11 3145728=stageCandidate11 := rfl

def runCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vindex_select" ∨ rows ≤ i) :
    (runCandidate11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate11]
  exact DenseRoundtrip.dense_frame rows "candidate_vindex_select" _ _ r i outside

#axiomsClean frameCandidate11

def widthCandidate12 (rows : Nat) : ComputeKernel :=
  let candidate_vindex_select_ptr : RegionName := "candidate_vindex_select"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = tl.load($(candidate_vindex_select_ptr) + ((((r12_z / $(2048)) % $(1536)) * $(2048)) + (r12_z % $(2048))), dtype=tl.bfloat16)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(candidate_vto_copy_2_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 3145728=stageCandidate12 := rfl

def runCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_2" ∨ rows ≤ i) :
    (runCandidate12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_2" _ _ r i outside

#axiomsClean frameCandidate12

end
end VeriTile.Triton.FP.PermuteProbabilityPair
