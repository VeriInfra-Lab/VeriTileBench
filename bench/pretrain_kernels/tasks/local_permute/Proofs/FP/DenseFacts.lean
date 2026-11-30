import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.DenseRun

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def tokenAddress (i : Nat) : Nat := ((i/2048)%256)*2048+i%2048
theorem tokenAddress_bound (i : Nat) : tokenAddress i<524288 := by unfold tokenAddress; omega

def gatheredAddress (s : State Word) (i : Nat) : Nat :=
  let index := (s.mem "candidate_vremainder" ((i/2048)%256)).read .int
  let rem := index - (if index<0 then -(256*((-index)/256)) else 256*(index/256))
  (rem*2048 + Int.ofNat (i%2048)).toNat
theorem gatheredAddress_bound (s : State Word) (i : Nat) :
    gatheredAddress s i<524288 := by
  let x := (s.mem "candidate_vremainder" ((i/2048)%256)).read .int
  change ((x - (if x<0 then -(256*((-x)/256)) else 256*(x/256)))*2048 + Int.ofNat (i%2048)).toNat < 524288
  have lane : (Int.ofNat (i % 2048)) < 2048 :=
    Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))
  apply (Int.toNat_lt' (by decide : (0 : Nat) < 524288)).mpr
  by_cases h : x < 0
  · simp only [if_pos h]
    have split := Int.emod_add_mul_ediv (-x) 256
    have nonnegative := Int.emod_nonneg (-x) (by decide : (256 : Int) ≠ 0)
    omega
  · simp only [if_neg h]
    have split := Int.emod_add_mul_ediv x 256
    have within := Int.emod_lt_of_pos x (by decide : (0 : Int) < 256)
    omega

private theorem asBFloat (w : Word) : (Cell.mk .bf16 w).read .bf16=w := rfl

theorem safeOriginal0 (rest : Algebra Word) (n : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "input0") (capacity : n≤524288) (output : n≤b "vto_copy_1") :
    Safety.traceSafeList (profile rest) b (widthOriginal0 n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  constructor
  · intro i
    change tokenAddress i.val < b "input0"
    exact (tokenAddress_bound i.val).trans_le cap0
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal0

theorem readOriginal0 (rest : Algebra Word) (n : Nat) (s : State Word)
    (i : Fin n) (read : (s.mem "input0" (tokenAddress i.val)).read .real=negativeInput) :
    (runOriginal0 rest n s).val.mem "vto_copy_1" i.val = Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal0]
  rw [PointwiseScratch.dense_at n "vto_copy_1" _ _ _ i.isLt]
  simp only [tokenAddress,gatheredAddress] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read]
  change Cell.mk .bf16 ((profile rest).cast none .real .bf16 negativeInput) = _
  rw [fp64_narrow rest]
  all_goals rfl

#axiomsClean readOriginal0

theorem safeOriginal1 (rest : Algebra Word) (n : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "vto_copy_1") (capacity : n≤524288) (output : n≤b "out") :
    Safety.traceSafeList (profile rest) b (widthOriginal1 n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  constructor
  · intro i
    change tokenAddress i.val < b "vto_copy_1"
    exact (tokenAddress_bound i.val).trans_le cap0
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal1

theorem readOriginal1 (rest : Algebra Word) (n : Nat) (s : State Word)
    (i : Fin n) (w : Word) (read : (s.mem "vto_copy_1" (tokenAddress i.val)).read .bf16=w) :
    (runOriginal1 rest n s).val.mem "out" i.val = Cell.mk .bf16 w := by
  simp only [runOriginal1]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [tokenAddress,gatheredAddress] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read]
  all_goals rfl

#axiomsClean readOriginal1

theorem safeCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "input0") (capacity : n≤524288) (output : n≤b "candidate_vto_copy_1") :
    Safety.traceSafeList (profile rest) b (widthCandidate3 n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  constructor
  · intro i
    change tokenAddress i.val < b "input0"
    exact (tokenAddress_bound i.val).trans_le cap0
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate3

theorem readCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word)
    (i : Fin n) (read : (s.mem "input0" (tokenAddress i.val)).read .real=negativeInput) :
    (runCandidate3 rest n s).val.mem "candidate_vto_copy_1" i.val = Cell.mk .bf16 (store16 minus16) := by
  simp only [runCandidate3]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_1" _ _ _ i.isLt]
  simp only [tokenAddress,gatheredAddress] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read]
  change Cell.mk .bf16 ((profile rest).cast none .real .bf16 negativeInput) = _
  rw [fp64_narrow rest]
  all_goals rfl

#axiomsClean readCandidate3

theorem safeCandidate6 (rest : Algebra Word) (n : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vsort_index") (capacity : n≤32768) (output : n≤b "candidate_vremainder") :
    Safety.traceSafeList (profile rest) b (widthCandidate6 n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  constructor
  · intro i
    exact i.isLt.trans_le (capacity.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate6

theorem safeCandidate7 (rest : Algebra Word) (n : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vto_copy_1") (cap1 : 256≤b "candidate_vremainder") (capacity : n≤524288) (output : n≤b "candidate_vindex_select") :
    Safety.traceSafeList (profile rest) b (widthCandidate7 n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  constructor
  · constructor
    · intro i
      change i.val/2048%256<b "candidate_vremainder"
      omega
    · intro i
      change gatheredAddress s i.val<b "candidate_vto_copy_1"
      exact (gatheredAddress_bound s i.val).trans_le cap0
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate7

theorem readCandidate7 (rest : Algebra Word) (n : Nat) (s : State Word)
    (i : Fin n) (w : Word) (read : (s.mem "candidate_vto_copy_1" (gatheredAddress s i.val)).read .bf16=w) :
    (runCandidate7 rest n s).val.mem "candidate_vindex_select" i.val = Cell.mk .bf16 w := by
  simp only [runCandidate7]
  rw [PointwiseScratch.dense_at n "candidate_vindex_select" _ _ _ i.isLt]
  simp only [tokenAddress,gatheredAddress] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read]
  change Cell.mk .bf16 (castZero rest none .bf16 .bf16 ((s.mem "candidate_vto_copy_1" (gatheredAddress s i.val)).read .bf16)) = _
  rw [show (s.mem "candidate_vto_copy_1" (gatheredAddress s i.val)).read .bf16=w from read]
  rfl
  all_goals rfl

#axiomsClean readCandidate7

theorem safeCandidate9 (rest : Algebra Word) (n : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vscatter_add") (capacity : n≤524288) (output : n≤b "out") :
    Safety.traceSafeList (profile rest) b (widthCandidate9 n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  constructor
  · intro i
    change tokenAddress i.val < b "candidate_vscatter_add"
    exact (tokenAddress_bound i.val).trans_le cap0
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate9

theorem readCandidate9 (rest : Algebra Word) (n : Nat) (s : State Word)
    (i : Fin n) (w : Word) (read : (s.mem "candidate_vscatter_add" (tokenAddress i.val)).read .bf16=w) :
    (runCandidate9 rest n s).val.mem "out" i.val = Cell.mk .bf16 w := by
  simp only [runCandidate9]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [tokenAddress,gatheredAddress] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read]
  all_goals rfl

#axiomsClean readCandidate9

end
end VeriTile.Triton.FP.PermutePair
