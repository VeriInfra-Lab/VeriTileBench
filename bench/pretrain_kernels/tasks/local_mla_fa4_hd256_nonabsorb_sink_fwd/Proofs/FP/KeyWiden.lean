import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original29Words
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyWiden

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices


structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r31","vmm_2","vto_copy_20"⟩
def candidateLayout : Layout := ⟨"r29","candidate_vmm_2","candidate_vto_copy_20"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_ptr := layout.source
  let vto_copy_16_ptr := layout.result
  muon_register_template [
    "r19_value" => layout.stem ++ "_value",
    "r19_z" => layout.stem ++ "_z"]
  (triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.load($(vmm_ptr) + ((((r19_z / $(32768)) % $(2)) * $(40960)) + (((r19_z / $(256)) % $(128)) * $(320)) + (r19_z % $(256))), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vto_copy_16_ptr) + r19_z, r19_value)
  })

def run (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // FP.Structural.run (model rest) (code layout rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 81920≤b layout.source) (fit : rows≤65536) (out : rows≤b layout.result) :
    Safety.traceSafeList (model rest) b (code layout rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frame (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠layout.result ∨ rows ≤ i) :
    (run layout rest rows s).val.mem r i=s.mem r i := by
  simp only [run]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows layout.result _ _ r i outside

#axiomsClean safe
#axiomsClean frame

theorem words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 81920 (fun a => bf (initialLatent (decide (a%320<256))))) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp sixteen32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*40960+i/256%128*320+i%256<81920 := by omega
  rw [in0 _ bound0,read_bf]
  have lane : (i/32768%2*40960+i/256%128*320+i%256)%320<256 := by omega
  simp only [lane, decide_true, initialLatent, if_true]
  change fp (FP.cast .fp32 .ieeeValue sixteen16)=_
  rw [upstream_values.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 164).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 155).take 5 := rfl

#axiomsClean candidate_source


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyWiden
