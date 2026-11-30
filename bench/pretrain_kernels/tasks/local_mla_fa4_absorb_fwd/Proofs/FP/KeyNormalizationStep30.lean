import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyNormalizationStep30

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open NormalizationWords

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

private def region (scratch name : String) : RegionName := ⟨scratch ++ name⟩

def code (scratch stem : String) (rows : Nat) : ComputeKernel :=
  let vto_copy_18_ptr := region scratch "vto_copy_18"
  let vpow_2_ptr := region scratch "vpow_2"
  muon_register_template [
    "r30_value" => stem ++ "_value",
    "r30_z" => stem ++ "_z" ]
  (triton {
    r30_z = tl.arange($(rows))
    r30_value = ((tl.load($(vto_copy_18_ptr) + ((((r30_z / $(65536)) % $(2)) * $(65536)) + (((r30_z / $(512)) % $(128)) * $(512)) + (r30_z % $(512))), dtype=tl.float32)) * (tl.load($(vto_copy_18_ptr) + ((((r30_z / $(65536)) % $(2)) * $(65536)) + (((r30_z / $(512)) % $(128)) * $(512)) + (r30_z % $(512))), dtype=tl.float32)))
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(vpow_2_ptr) + r30_z, r30_value)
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
    (read0 : 131072≤b (region scratch "vto_copy_18")) (fit : rows≤131072) (out : rows≤b (region scratch "vpow_2")) :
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

theorem frame (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠(region scratch "vpow_2") ∨ rows ≤ i) :
    (evaluate scratch stem rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (region scratch "vpow_2") _ _ r i outside

theorem words (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072)
    (in0 : MemoryAs s (region scratch "vto_copy_18") 131072 (fun a => fp sixteen32)) :
    MemoryAs (evaluate scratch stem rest rows s).val (region scratch "vpow_2") rows (fun _ => fp square32) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vpow_2") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/65536%2*65536+i/512%128*512+i%512<131072 := by omega
  rw [in0 _ bound0,read_fp]
  change fp (FP.mul .ieeeValue sixteen32 sixteen32)=_
  rw [upstream_values.2.2.1]

theorem original_source :
    (code "" "r30" 131072).surfaceBody =
      ((Kernels.original.surfaceBody.drop 159).take 5) := rfl

theorem candidate_source :
    (code "candidate_" "r28" 131072).surfaceBody =
      ((Kernels.candidate.surfaceBody.drop 150).take 5) := rfl

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyNormalizationStep30
