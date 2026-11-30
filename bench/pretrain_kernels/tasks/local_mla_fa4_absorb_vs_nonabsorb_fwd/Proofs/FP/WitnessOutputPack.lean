import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessValueDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot64
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessOutputPack
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r80_z = tl.arange($(rows))
    r80_value = tl.where(((r80_z / $(4096)) % $(256)) < $(128), tl.load($(candidate_vmm_4_ptr) + (((((((r80_z / $(512)) % $(8)) * $(128)) + (((r80_z / $(4096)) % $(256)) - $(0))) % $(1024)) * $(512)) + (r80_z % $(512))), dtype=tl.bfloat16), tl.load($(candidate_vmm_6_ptr) + (((((((r80_z / $(512)) % $(8)) * $(128)) + (((r80_z / $(4096)) % $(256)) - $(128))) % $(1024)) * $(512)) + (r80_z % $(512))), dtype=tl.bfloat16))
    r80_value = r80_value.to(tl.bfloat16)
    r80_value = tl.broadcast_to(r80_value, [$(rows)])
    tl.store($(candidate_vcat_2_ptr) + r80_z, r80_value)
  }

theorem code_exact : (code 1048576).surfaceBody = ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 426).take 5) := rfl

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
    (read0 : 524288≤b "candidate_vmm_4") (read1 : 524288≤b "candidate_vmm_6") (fit : rows≤1048576) (out : rows≤b "candidate_vcat_2") :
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_2" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vcat_2" _ _ r i outside

#axiomsClean code_exact
#axiomsClean safe
#axiomsClean frame

def ObservedRows (s : State Word) : Prop :=
  ∀ (group : Fin 8) (lane : Fin 512),
    s.mem "candidate_vcat_2" (group.val * 512 + lane.val) = bf queryWord

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : WitnessValueDot.FirstValueRows s) (complete : 4096 ≤ rows) :
    ObservedRows (evaluate rest rows s).val := by
  intro g l
  let i := g.val * 512 + l.val
  have gh := g.isLt
  have lh := l.isLt
  have bounded : i < rows := by dsimp [i]; omega
  change (evaluate rest rows s).val.mem "candidate_vcat_2" i = _
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i bounded]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have row : i / 4096 % 256 = 0 := by dsimp [i]; omega
  have group : i / 512 % 8 = g.val := by dsimp [i]; omega
  have lane : i % 512 = l.val := by dsimp [i]; omega
  simp only [row,group,lane,Nat.zero_lt_succ,if_true,Nat.sub_zero,Nat.add_zero]
  rw [show g.val * 128 % 1024 = g.val * 128 by omega]
  have same : g.val * 128 * 512 + l.val = g.val * 65536 + l.val := by omega
  rw [same,input g l,read_bf]
  rfl

#axiomsClean words
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessOutputPack
