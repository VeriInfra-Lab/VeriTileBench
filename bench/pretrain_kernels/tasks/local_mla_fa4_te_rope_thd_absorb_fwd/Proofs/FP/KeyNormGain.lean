import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.support.FP.DenseRoundtrip
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.KeyNormGain

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.cast(tl.load($(candidate_vto_copy_4_ptr) + (r33_z % $(512)), dtype=tl.bfloat16), tl.float32) * tl.load($(candidate_vmul_15_ptr) + ((((r33_z / $(512)) % $(128)) * $(512)) + (r33_z % $(512))), dtype=tl.float32))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(candidate_vmul_16_ptr) + r33_z, r33_value)
  }

theorem source (shifted : Bool) :
    (code 65536).surfaceBody = ((SourceLayout.candidateBody shifted).drop 176).take 5 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 512≤b "candidate_vto_copy_4") (read1 : 65536≤b "candidate_vmul_15") (fit : rows≤65536) (out : rows≤b "candidate_vmul_16") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_16" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vmul_16" _ _ r i outside

theorem readback (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf ScoreWitness.keyLatent))
    (in1 : MemoryAs s "candidate_vmul_15" 65536 (fun a => fp one32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_16" rows (fun _ => fp normalizedGamma) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmul_16" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i%512<512 := by omega
  rw [in0 _ bound0,read_bf]
  have bound1 : i/512%128*512+i%512<65536 := by omega
  rw [in1 _ bound1,read_fp]
  have widened : (model rest).cast (some .fp32) .bf16 .real (store16 ScoreWitness.keyLatent) =
      store32 normalizedGamma := congrArg store32 widened_gamma.1
  rw [widened]
  change fp (FP.mul .ieeeValue normalizedGamma one32) = _
  exact congrArg fp widened_gamma.2

#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean readback

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.KeyNormGain
