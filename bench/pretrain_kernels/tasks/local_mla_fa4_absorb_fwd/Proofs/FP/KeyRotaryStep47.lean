import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyRotaryStep47

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

private def region (scratch name : String) : RegionName := ⟨scratch ++ name⟩

def code (scratch stem : String) (rows : Nat) : ComputeKernel :=
  let vmul_15_ptr := region scratch "vmul_15"
  let vmul_16_ptr := region scratch "vmul_16"
  let vsub_1_ptr := region scratch "vsub_1"
  muon_register_template [
    "r47_value" => stem ++ "_value",
    "r47_z" => stem ++ "_z" ]
  (triton {
    r47_z = tl.arange($(rows))
    r47_value = (tl.load($(vmul_15_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_16_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16))
    r47_value = r47_value.to(tl.bfloat16)
    r47_value = tl.broadcast_to(r47_value, [$(rows)])
    tl.store($(vsub_1_ptr) + r47_z, r47_value)
  })

def evaluate (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code scratch stem rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 8192≤b (region scratch "vmul_15")) (read1 : 8192≤b (region scratch "vmul_16")) (fit : rows≤8192) (out : rows≤b (region scratch "vsub_1")) :
    Safety.traceSafeList (model rest) b (code scratch stem rows).surfaceBody s := by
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

theorem frame (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠(region scratch "vsub_1") ∨ rows ≤ i) :
    (evaluate scratch stem rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (region scratch "vsub_1") _ _ r i outside

theorem words (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8192)
    (in0 : MemoryAs s (region scratch "vmul_15") 8192 (fun a => bf plus16))
    (in1 : MemoryAs s (region scratch "vmul_16") 8192 (fun a => bf plus16)) :
    MemoryAs (evaluate scratch stem rest rows s).val (region scratch "vsub_1") rows (fun _ => bf plus16) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vsub_1") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/4096%2*4096+i/32%128*32+i%32<8192 := by omega
  rw [in0 _ addr,read_bf,in1 _ addr,read_bf]
  change bf (FP.sub .ieeeValue plus16 plus16)=_
  rw [strict_zero.2.2.2.2.2.2.2.2.1]

theorem original_source :
    (code "" "r47" 8192).surfaceBody =
      ((Kernels.original.surfaceBody.drop 248).take 5) := rfl

theorem candidate_source :
    (code "candidate_" "r44" 8192).surfaceBody =
      ((Kernels.candidate.surfaceBody.drop 231).take 5) := rfl

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyRotaryStep47
