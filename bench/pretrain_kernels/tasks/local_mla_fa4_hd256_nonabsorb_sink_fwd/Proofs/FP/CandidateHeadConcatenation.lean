import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.HeadConcatValues

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateHeadConcatenation

open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate51 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r53_z = tl.arange($(rows))
    r53_value = tl.where((r53_z % $(256)) < $(192), tl.load($(candidate_vmm_1_ptr) + ((((((((r53_z / $(2048)) % $(256)) * $(1536)) + (((r53_z / $(256)) % $(8)) * $(192)) + ((r53_z % $(256)) - $(0))) / $(196608)) % $(2)) * $(262144)) + (((((((r53_z / $(2048)) % $(256)) * $(1536)) + (((r53_z / $(256)) % $(8)) * $(192)) + ((r53_z % $(256)) - $(0))) / $(1536)) % $(128)) * $(2048)) + (((((((r53_z / $(2048)) % $(256)) * $(1536)) + (((r53_z / $(256)) % $(8)) * $(192)) + ((r53_z % $(256)) - $(0))) / $(192)) % $(8)) * $(256)) + (((((r53_z / $(2048)) % $(256)) * $(1536)) + (((r53_z / $(256)) % $(8)) * $(192)) + ((r53_z % $(256)) - $(0))) % $(192))), dtype=tl.bfloat16), tl.load($(candidate_vcat_ptr) + ((((((((r53_z / $(2048)) % $(256)) * $(512)) + (((r53_z / $(256)) % $(8)) * $(64)) + ((r53_z % $(256)) - $(192))) / $(65536)) % $(2)) * $(65536)) + (((((((r53_z / $(2048)) % $(256)) * $(512)) + (((r53_z / $(256)) % $(8)) * $(64)) + ((r53_z % $(256)) - $(192))) / $(64)) % $(8)) * $(8192)) + (((((((r53_z / $(2048)) % $(256)) * $(512)) + (((r53_z / $(256)) % $(8)) * $(64)) + ((r53_z % $(256)) - $(192))) / $(512)) % $(128)) * $(64)) + (((((r53_z / $(2048)) % $(256)) * $(512)) + (((r53_z / $(256)) % $(8)) * $(64)) + ((r53_z % $(256)) - $(192))) % $(64))), dtype=tl.bfloat16))
    r53_value = r53_value.to(tl.bfloat16)
    r53_value = tl.broadcast_to(r53_value, [$(rows)])
    tl.store($(candidate_vcat_2_ptr) + r53_z, r53_value)
  }

theorem widthCandidate51_exact : (widthCandidate51 524288).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 274).take 5 := rfl

def runCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate51 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmm_1") (read1 : 131072≤b "candidate_vcat") (fit : rows≤524288) (out : rows≤b "candidate_vcat_2") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate51 rows).surfaceBody s := by
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_2" ∨ rows ≤ i) :
    (runCandidate51 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate51]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_2" _ _ r i outside

#axiomsClean widthCandidate51_exact
#axiomsClean safeCandidate51
#axiomsClean frameCandidate51

theorem stageWordsCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (origin : MemoryAs s "candidate_vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))))
    (rotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    MemoryAs (runCandidate51 rest rows s).val "candidate_vcat_2" rows
      (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate51]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  let p := i/2048%256*1536+i/256%8*192+i%256
  let left := p/196608%2*262144+p/1536%128*2048+p/192%8*256+p%192
  let right := (i/2048%256*512+i/256%8*64+(i%256-192))/65536%2*65536+(i/2048%256*512+i/256%8*64+(i%256-192))/64%8*8192+(i/2048%256*512+i/256%8*64+(i%256-192))/512%128*64+(i/2048%256*512+i/256%8*64+(i%256-192))%64
  by_cases active : i % 256 < 192
  · have leftBound : left < 524288 := by
      dsimp only [left, p]
      omega
    have lane : left % 256 = i % 256 := by
      dsimp only [left, p]
      omega
    rw [if_pos active, origin left leftBound, read_bf, lane]
    rfl
  · have rightBound : right < 131072 := by
      dsimp only [right]
      omega
    have absent : i % 256 ≠ 0 := by omega
    rw [if_neg active, rotary right rightBound, read_bf, decide_eq_false absent]
    rfl

#axiomsClean stageWordsCandidate51

def widthCandidate52 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  triton {
    r54_z = tl.arange($(rows))
    r54_value = tl.where((r54_z % $(256)) < $(192), tl.load($(candidate_vbmm_ptr) + ((((((((r54_z / $(2048)) % $(256)) * $(1536)) + (((r54_z / $(256)) % $(8)) * $(192)) + ((r54_z % $(256)) - $(0))) / $(1536)) % $(256)) * $(1536)) + (((((((r54_z / $(2048)) % $(256)) * $(1536)) + (((r54_z / $(256)) % $(8)) * $(192)) + ((r54_z % $(256)) - $(0))) / $(192)) % $(8)) * $(192)) + (((((r54_z / $(2048)) % $(256)) * $(1536)) + (((r54_z / $(256)) % $(8)) * $(192)) + ((r54_z % $(256)) - $(0))) % $(192))), dtype=tl.bfloat16), tl.load($(candidate_vcat_1_ptr) + ((((((((r54_z / $(2048)) % $(256)) * $(64)) + ((r54_z % $(256)) - $(192))) / $(8192)) % $(2)) * $(8192)) + (((((((r54_z / $(2048)) % $(256)) * $(64)) + ((r54_z % $(256)) - $(192))) / $(64)) % $(128)) * $(64)) + (((((r54_z / $(2048)) % $(256)) * $(64)) + ((r54_z % $(256)) - $(192))) % $(64))), dtype=tl.bfloat16))
    r54_value = r54_value.to(tl.bfloat16)
    r54_value = tl.broadcast_to(r54_value, [$(rows)])
    tl.store($(candidate_vcat_3_ptr) + r54_z, r54_value)
  }

theorem widthCandidate52_exact : (widthCandidate52 524288).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 279).take 5 := rfl

def runCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate52 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 393216≤b "candidate_vbmm") (read1 : 16384≤b "candidate_vcat_1") (fit : rows≤524288) (out : rows≤b "candidate_vcat_3") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate52 rows).surfaceBody s := by
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_3" ∨ rows ≤ i) :
    (runCandidate52 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate52]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_3" _ _ r i outside

#axiomsClean widthCandidate52_exact
#axiomsClean safeCandidate52
#axiomsClean frameCandidate52

theorem stageWordsCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (origin : MemoryAs s "candidate_vbmm" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))))
    (rotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    MemoryAs (runCandidate52 rest rows s).val "candidate_vcat_3" rows
      (fun a => bf (headLane Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate52]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  let p := i/2048%256*1536+i/256%8*192+i%256
  let left := p/1536%256*1536+p/192%8*192+p%192
  let right := (i/2048%256*64+(i%256-192))/8192%2*8192+(i/2048%256*64+(i%256-192))/64%128*64+(i%256-192)%64
  by_cases active : i % 256 < 192
  · have leftBound : left < 393216 := by
      dsimp only [left, p]
      omega
    have lane : left % 192 = i % 256 := by
      dsimp only [left, p]
      omega
    rw [if_pos active, origin left leftBound, read_bf, lane]
    rfl
  · have rightBound : right < 16384 := by
      dsimp only [right]
      omega
    have absent : i % 256 ≠ 0 := by omega
    rw [if_neg active, rotary right rightBound, read_bf, decide_eq_false absent]
    rfl

#axiomsClean stageWordsCandidate52

def widthCandidate53 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_22"
  triton {
    r55_z = tl.arange($(rows))
    r55_value = tl.load($(candidate_vcat_2_ptr) + ((((r55_z / $(256)) % $(128)) * $(2048)) + (((r55_z / $(32768)) % $(8)) * $(256)) + (r55_z % $(256))), dtype=tl.bfloat16)
    r55_value = r55_value.to(tl.float32)
    r55_value = tl.broadcast_to(r55_value, [$(rows)])
    tl.store($(candidate_vto_copy_20_ptr) + r55_z, r55_value)
  }

theorem widthCandidate53_exact : (widthCandidate53 262144).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 284).take 5 := rfl

def runCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate53 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_2") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_22") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate53 rows).surfaceBody s := by
  simp [widthCandidate53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_22" ∨ rows ≤ i) :
    (runCandidate53 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate53]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_22" _ _ r i outside

#axiomsClean widthCandidate53_exact
#axiomsClean safeCandidate53
#axiomsClean frameCandidate53

theorem stageWordsCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_2" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate53 rest rows s).val "candidate_vto_copy_22" rows
      (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate53]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_22" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate53

def widthCandidate54 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_23"
  triton {
    r56_z = tl.arange($(rows))
    r56_value = tl.load($(candidate_vcat_3_ptr) + ((((r56_z / $(256)) % $(128)) * $(2048)) + (((r56_z / $(32768)) % $(8)) * $(256)) + (r56_z % $(256))), dtype=tl.bfloat16)
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(rows)])
    tl.store($(candidate_vto_copy_21_ptr) + r56_z, r56_value)
  }

theorem widthCandidate54_exact : (widthCandidate54 262144).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 289).take 5 := rfl

def runCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate54 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_3") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_23") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate54 rows).surfaceBody s := by
  simp [widthCandidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_23" ∨ rows ≤ i) :
    (runCandidate54 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate54]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_23" _ _ r i outside

#axiomsClean widthCandidate54_exact
#axiomsClean safeCandidate54
#axiomsClean frameCandidate54

theorem stageWordsCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_3" 524288 (fun a => bf (headLane Bool.false (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate54 rest rows s).val "candidate_vto_copy_23" rows
      (fun a => fp (headLane32 Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate54]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_23" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate54

def widthCandidate64 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_26"
  triton {
    r68_z = tl.arange($(rows))
    r68_value = tl.load($(candidate_vcat_2_ptr) + ((((r68_z / $(256)) % $(128)) * $(2048)) + (((r68_z / $(32768)) % $(8)) * $(256)) + (r68_z % $(256)) + $(262144)), dtype=tl.bfloat16)
    r68_value = r68_value.to(tl.float32)
    r68_value = tl.broadcast_to(r68_value, [$(rows)])
    tl.store($(candidate_vto_copy_23_ptr) + r68_z, r68_value)
  }

theorem widthCandidate64_exact : (widthCandidate64 262144).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 350).take 5 := rfl

def runCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate64 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_2") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_26") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate64 rows).surfaceBody s := by
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_26" ∨ rows ≤ i) :
    (runCandidate64 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate64]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_26" _ _ r i outside

#axiomsClean widthCandidate64_exact
#axiomsClean safeCandidate64
#axiomsClean frameCandidate64

theorem stageWordsCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_2" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate64 rest rows s).val "candidate_vto_copy_26" rows
      (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate64]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_26" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256+262144<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256+262144)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate64

def widthCandidate65 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_27"
  triton {
    r69_z = tl.arange($(rows))
    r69_value = tl.load($(candidate_vcat_3_ptr) + ((((r69_z / $(256)) % $(128)) * $(2048)) + (((r69_z / $(32768)) % $(8)) * $(256)) + (r69_z % $(256)) + $(262144)), dtype=tl.bfloat16)
    r69_value = r69_value.to(tl.float32)
    r69_value = tl.broadcast_to(r69_value, [$(rows)])
    tl.store($(candidate_vto_copy_24_ptr) + r69_z, r69_value)
  }

theorem widthCandidate65_exact : (widthCandidate65 262144).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 355).take 5 := rfl

def runCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate65 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_3") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_27") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate65 rows).surfaceBody s := by
  simp [widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_27" ∨ rows ≤ i) :
    (runCandidate65 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate65]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_27" _ _ r i outside

#axiomsClean widthCandidate65_exact
#axiomsClean safeCandidate65
#axiomsClean frameCandidate65

theorem stageWordsCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_3" 524288 (fun a => bf (headLane Bool.false (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate65 rest rows s).val "candidate_vto_copy_27" rows
      (fun a => fp (headLane32 Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate65]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_27" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256+262144<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256+262144)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate65

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateHeadConcatenation
