import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalHeadConcatenation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.HeadConcatenationExecution.OriginalKey

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane witnessRest)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (bounds)
open RotaryExecution (one_write)
open VeriTile.Triton.FP.HD256NonAbsorbScore.OriginalHeadConcatenation

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 19500000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem at_source {M : Algebra Word} {code source : List ComputeStmt}
    {s t : State Word} (proof : Trace M bounds code s t) (same : code = source) :
    Trace M bounds source s t := same ▸ proof

attribute [local irreducible] runOriginal53At in
private theorem apply_head (rest : Algebra Word) (rows : Nat) (fit : rows ≤ 524288) (s : State Word)
    (origin : MemoryAs s "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))))
    (rotated : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (addressedOriginal53 262144 32768 458752 rows).surfaceBody s t ∧
      MemoryAs t "vcat_3" rows (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) ∧ Frames [("vcat_3",rows)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runOriginal53 primitive rows s
  have traced : Trace (SinkPreparation.model rest) bounds (addressedOriginal53 262144 32768 458752 rows).surfaceBody s next.val :=
    ⟨next.property, safeOriginal53 primitive rows s bounds
      (by decide +kernel) (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("vcat_3",rows)] s next.val := one_write (frameOriginal53 primitive rows s)
  have values : MemoryAs next.val "vcat_3" rows (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) :=
    stageWordsOriginal53 primitive rows s origin rotated
  exact ⟨next.val,traced,values,frame⟩

theorem execute (rest : Algebra Word) (s : State Word)
    (origin : MemoryAs s "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))))
    (rotated : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.original.surfaceBody.drop 288).take 5) s t ∧
      MemoryAs t "vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) ∧ Frames [("vcat_3",524288)] s t := by
  obtain ⟨t,ran,values,frame⟩ := apply_head rest 524288 (Nat.le_refl _) s origin rotated
  exact ⟨t,at_source ran widthOriginal53_exact,values,frame⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.HeadConcatenationExecution.OriginalKey
