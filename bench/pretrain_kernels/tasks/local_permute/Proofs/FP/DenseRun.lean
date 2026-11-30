import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

def widthOriginal0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(2048)) % $(256)) * $(2048)) + (r0_z % $(2048))), dtype=tl.float64)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vto_copy_1_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 524288=stageOriginal0 := rfl

def runOriginal0 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (profile rest) (widthOriginal0 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem frameOriginal0 (rest : Algebra Word) (n : Nat) (s : State Word)
    (q : RegionName) (j : Nat) (exterior : q≠"vto_copy_1" ∨ n≤j) :
    (runOriginal0 rest n s).val.mem q j=s.mem q j := by
  simp only [runOriginal0]
  exact DenseRoundtrip.dense_frame n "vto_copy_1" _ _ q j exterior

#axiomsClean frameOriginal0

def widthOriginal1 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vto_copy_1_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal1_exact : widthOriginal1 524288=stageOriginal1 := rfl

def runOriginal1 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (profile rest) (widthOriginal1 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem frameOriginal1 (rest : Algebra Word) (n : Nat) (s : State Word)
    (q : RegionName) (j : Nat) (exterior : q≠"out" ∨ n≤j) :
    (runOriginal1 rest n s).val.mem q j=s.mem q j := by
  simp only [runOriginal1]
  exact DenseRoundtrip.dense_frame n "out" _ _ q j exterior

#axiomsClean frameOriginal1

def widthCandidate3 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.load($(input0_ptr) + ((((r3_z / $(2048)) % $(256)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float64)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vto_copy_1_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 524288=stageCandidate3 := rfl

def runCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (profile rest) (widthCandidate3 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem frameCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word)
    (q : RegionName) (j : Nat) (exterior : q≠"candidate_vto_copy_1" ∨ n≤j) :
    (runCandidate3 rest n s).val.mem q j=s.mem q j := by
  simp only [runCandidate3]
  exact DenseRoundtrip.dense_frame n "candidate_vto_copy_1" _ _ q j exterior

#axiomsClean frameCandidate3

def widthCandidate6 (n : Nat) : ComputeKernel :=
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  triton {
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(candidate_vsort_index_ptr) + r6_z, dtype=tl.int64) % tl.full([], $(256), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_vremainder_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 256=stageCandidate6 := rfl

def runCandidate6 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (profile rest) (widthCandidate6 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem frameCandidate6 (rest : Algebra Word) (n : Nat) (s : State Word)
    (q : RegionName) (j : Nat) (exterior : q≠"candidate_vremainder" ∨ n≤j) :
    (runCandidate6 rest n s).val.mem q j=s.mem q j := by
  simp only [runCandidate6]
  exact DenseRoundtrip.dense_frame n "candidate_vremainder" _ _ q j exterior

#axiomsClean frameCandidate6

def widthCandidate7 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_select_ptr : RegionName := "candidate_vindex_select"
  triton {
    r7_z = tl.arange($(n))
    r7_value = tl.load($(candidate_vto_copy_1_ptr) + (((tl.load($(candidate_vremainder_ptr) + ((r7_z / $(2048)) % $(256)), dtype=tl.int64) % $(256)) * $(2048)) + (r7_z % $(2048))), dtype=tl.bfloat16)
    r7_value = r7_value.to(tl.bfloat16)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(candidate_vindex_select_ptr) + r7_z, r7_value)
  }

theorem widthCandidate7_exact : widthCandidate7 524288=stageCandidate7 := rfl

def runCandidate7 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (profile rest) (widthCandidate7 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem frameCandidate7 (rest : Algebra Word) (n : Nat) (s : State Word)
    (q : RegionName) (j : Nat) (exterior : q≠"candidate_vindex_select" ∨ n≤j) :
    (runCandidate7 rest n s).val.mem q j=s.mem q j := by
  simp only [runCandidate7]
  exact DenseRoundtrip.dense_frame n "candidate_vindex_select" _ _ q j exterior

#axiomsClean frameCandidate7

def widthCandidate9 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vscatter_add_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate9_exact : widthCandidate9 524288=stageCandidate9 := rfl

def runCandidate9 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (profile rest) (widthCandidate9 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem frameCandidate9 (rest : Algebra Word) (n : Nat) (s : State Word)
    (q : RegionName) (j : Nat) (exterior : q≠"out" ∨ n≤j) :
    (runCandidate9 rest n s).val.mem q j=s.mem q j := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame n "out" _ _ q j exterior

#axiomsClean frameCandidate9

end
end VeriTile.Triton.FP.PermutePair
