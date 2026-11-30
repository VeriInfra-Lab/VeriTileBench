import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FirstCandidateValues
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateOutputJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  triton {
    r106_z = tl.arange($(rows))
    r106_value = tl.where(((r106_z / $(4096)) % $(128)) < $(48), tl.load($(candidate_vmm_4_ptr) + (((((((r106_z / $(512)) % $(8)) * $(48)) + (((r106_z / $(4096)) % $(128)) - $(0))) % $(384)) * $(512)) + (r106_z % $(512))), dtype=tl.bfloat16), tl.where(((r106_z / $(4096)) % $(128)) < $(64), tl.load($(candidate_vmm_6_ptr) + (((((((r106_z / $(512)) % $(8)) * $(16)) + (((r106_z / $(4096)) % $(128)) - $(48))) % $(128)) * $(512)) + (r106_z % $(512))), dtype=tl.bfloat16), tl.load($(candidate_vmm_8_ptr) + (((((((r106_z / $(512)) % $(8)) * $(64)) + (((r106_z / $(4096)) % $(128)) - $(64))) % $(512)) * $(512)) + (r106_z % $(512))), dtype=tl.bfloat16)))
    r106_value = r106_value.to(tl.bfloat16)
    r106_value = tl.broadcast_to(r106_value, [$(rows)])
    tl.store($(candidate_vcat_7_ptr) + r106_z, r106_value)
  }

theorem source (shifted : Bool) :
    (code 524288).surfaceBody = ((SourceLayout.candidateBody shifted).drop 564).take 5 := by
  cases shifted <;> rfl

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
    (read0 : 196608≤b "candidate_vmm_4") (read1 : 65536≤b "candidate_vmm_6") (read2 : 262144≤b "candidate_vmm_8") (fit : rows≤524288) (out : rows≤b "candidate_vcat_7") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_7" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vcat_7" _ _ r i outside



def ObservedRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 512), s.mem "candidate_vcat_7" (g.val * 512 + i.val) = bf ScoreWitness.keyLatent

theorem words (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (first : FirstCandidateValues.FirstValueRows s) : ObservedRows (evaluate M rows s).val := by
  intro g lane
  let i := g.val * 512 + lane.val
  have gh := g.isLt
  have lh := lane.isLt
  have inside : i < rows := by dsimp [i]; omega
  have token : i / 4096 % 128 = 0 := by dsimp [i]; omega
  have head : i / 512 % 8 = g.val := by dsimp [i]; omega
  have col : i % 512 = lane.val := by dsimp [i]; omega
  have block : g.val * 48 % 384 = g.val * 48 := Nat.mod_eq_of_lt (by omega)
  change (evaluate M rows s).val.mem "candidate_vcat_7" i = _
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_7" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [token, head, col]
  simp only [Nat.zero_sub, Nat.add_zero, block]
  norm_num
  have addr : g.val * 48 * 512 + lane.val = g.val * 24576 + lane.val := by omega
  rw [addr, first g lane, read_bf]
  rfl

#axiomsClean source
#axiomsClean safe
#axiomsClean words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateOutputJoin
