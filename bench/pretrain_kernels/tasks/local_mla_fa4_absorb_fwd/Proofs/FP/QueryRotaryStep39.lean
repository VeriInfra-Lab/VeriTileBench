import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.QueryRotaryStep39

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
  let vmm_1_ptr := region scratch "vmm_1"
  let vmul_12_ptr := region scratch "vmul_12"
  muon_register_template [
    "r39_value" => stem ++ "_value",
    "r39_z" => stem ++ "_z" ]
  (triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(vmm_1_ptr) + ((((r39_z / $(32768)) % $(2)) * $(196608)) + (((r39_z / $(32)) % $(128)) * $(1536)) + (((r39_z / $(4096)) % $(8)) * $(192)) + ((r39_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r39_value = r39_value.to(tl.bfloat16)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(vmul_12_ptr) + r39_z, r39_value)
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
    (read0 : 393216≤b (region scratch "vmm_1")) (fit : rows≤65536) (out : rows≤b (region scratch "vmul_12")) :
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
    (r : RegionName) (i : Nat) (outside : r≠(region scratch "vmul_12") ∨ rows ≤ i) :
    (evaluate scratch stem rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (region scratch "vmul_12") _ _ r i outside

theorem words (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s (region scratch "vmm_1") 393216 (fun a => bf (headLane Bool.true (decide (a%192=0))))) :
    MemoryAs (evaluate scratch stem rest rows s).val (region scratch "vmul_12") rows (fun _ => bf plus16) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_12") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129<393216 := by omega
  have unused : ¬ ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)%192=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)%192=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

theorem original_source :
    (code "" "r39" 65536).surfaceBody =
      ((Kernels.original.surfaceBody.drop 208).take 5) := rfl

theorem candidate_source :
    (code "candidate_" "r36" 65536).surfaceBody =
      ((Kernels.candidate.surfaceBody.drop 191).take 5) := rfl

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.QueryRotaryStep39
