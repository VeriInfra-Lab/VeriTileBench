import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateOutputJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_8_ptr : RegionName := "candidate_vcat_8"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  triton {
    r99_z = tl.arange($(rows))
    r99_value = tl.where(((r99_z / $(2048)) % $(128)) < $(48), tl.load($(candidate_vbmm_3_ptr) + ((((((((r99_z / $(256)) % $(8)) * $(12288)) + ((((r99_z / $(2048)) % $(128)) - $(0)) * $(256)) + (r99_z % $(256))) / $(12288)) % $(8)) * $(12288)) + ((((((r99_z / $(256)) % $(8)) * $(48)) + (((r99_z / $(2048)) % $(128)) - $(0))) % $(48)) * $(256)) + (r99_z % $(256))), dtype=tl.bfloat16), tl.where(((r99_z / $(2048)) % $(128)) < $(64), tl.load($(candidate_vbmm_5_ptr) + ((((((((r99_z / $(256)) % $(8)) * $(4096)) + ((((r99_z / $(2048)) % $(128)) - $(48)) * $(256)) + (r99_z % $(256))) / $(4096)) % $(8)) * $(4096)) + ((((((r99_z / $(256)) % $(8)) * $(16)) + (((r99_z / $(2048)) % $(128)) - $(48))) % $(16)) * $(256)) + (r99_z % $(256))), dtype=tl.bfloat16), tl.load($(candidate_vbmm_7_ptr) + ((((((((r99_z / $(256)) % $(8)) * $(16384)) + ((((r99_z / $(2048)) % $(128)) - $(64)) * $(256)) + (r99_z % $(256))) / $(16384)) % $(8)) * $(16384)) + ((((((r99_z / $(256)) % $(8)) * $(64)) + (((r99_z / $(2048)) % $(128)) - $(64))) % $(64)) * $(256)) + (r99_z % $(256))), dtype=tl.bfloat16)))
    r99_value = r99_value.to(tl.bfloat16)
    r99_value = tl.broadcast_to(r99_value, [$(rows)])
    tl.store($(candidate_vcat_8_ptr) + r99_z, r99_value)
  }

theorem source :
    (code 262144).surfaceBody = ((Kernels.candidate.surfaceBody).drop 506).take 5 := by
  rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vbmm_3") (read1 : 32768≤b "candidate_vbmm_5") (read2 : 131072≤b "candidate_vbmm_7") (fit : rows≤262144) (out : rows≤b "candidate_vcat_8") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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
    | refine Nat.lt_of_lt_of_le ?_ read2
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_8" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vcat_8" _ _ r i outside



def ObservedRows (s : State Word) : Prop :=
  MemoryAs s "candidate_vcat_8" 2048 (fun _ => bf plus16)

theorem words (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 2048 ≤ rows)
    (first : FirstValues.ZeroRows s) : ObservedRows (evaluate M rows s).val := by
  intro i observed
  have inside : i < rows := observed.trans_le fits
  let g : Fin 8 := ⟨i / 256 % 8, by omega⟩
  let lane : Fin 256 := ⟨i % 256, by omega⟩
  have token : i / 2048 % 128 = 0 := by omega
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_8" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [token]
  simp only [Nat.zero_sub, Nat.zero_mul, Nat.add_zero]
  norm_num
  have r0 : ((i / 256 % 8 * 12288 + i % 256) / 12288 % 8 * 12288 + i % 256) =
      g.val * 12288 + lane.val := by
    dsimp only [g, lane]
    omega
  rw [r0, first g lane, read_bf] <;> rfl

#axiomsClean source
#axiomsClean safe
#axiomsClean words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateOutputJoin
