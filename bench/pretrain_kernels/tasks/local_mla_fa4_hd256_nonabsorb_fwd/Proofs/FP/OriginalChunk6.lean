import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original59OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original60OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original61OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code pinned : List ComputeStmt} {s t : State Word}
    (same : code = pinned) (ran : Trace M b code s t) :
    Trace M b pinned s t := same ▸ ran

attribute [local irreducible] runOriginal59 in
private theorem copy_softmax (rest : Algebra Word) (limits : RegionName → Nat)
    (s : State Word) (rows : Nat) (fit : rows ≤ 262144)
    (softmaxBound : 262144 ≤ limits "vsoftmax") (outBound : rows ≤ limits "vto_copy_21")
    (inputs : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    ∃ t, Trace (model rest) limits (NonAbsorbWideScore.widthOriginal59 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "vto_copy_21" ∨ rows ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "vto_copy_21" rows (fun _ => bf nan16) := by
  let result := runOriginal59 rest rows s
  exact ⟨result.val, ⟨result.property, safeOriginal59 rest rows s limits softmaxBound fit outBound⟩,
    frameOriginal59 rest rows s, stageWordsOriginal59 rest rows s fit inputs⟩

attribute [local irreducible] runOriginal62 in
private theorem copy_to_output (rest : Algebra Word) (limits : RegionName → Nat)
    (s : State Word) (rows : Nat) (nonempty : 0 < rows)
    (sourceBound : 131072 ≤ limits "vmm_4") (fit : rows ≤ 131072) (outBound : rows ≤ limits "out")
    (first : s.mem "vmm_4" 0 = bf nan16) :
    ∃ t, Trace (model rest) limits (NonAbsorbWideScore.widthOriginal62 rows).surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  let result := runOriginal62 rest rows s
  exact ⟨result.val, ⟨result.property, safeOriginal62 rest rows s limits sourceBound fit outBound⟩,
    stageWordsOriginal62 rest rows s nonempty first⟩

theorem original_chunk6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vmm_3 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (mem_vsoftmax : MemoryAs s "vsoftmax" 262144 (fun _=>fp nan32))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original59.surfaceBody ++ (original60.surfaceBody ++ (original61.surfaceBody ++ (original62.surfaceBody)))) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s59, fromSoftmax, frame59, words59⟩ :=
    copy_softmax primitive b s 262144 (Nat.le_refl _)
      (fit "vsoftmax" 262144 (by decide)) (fit "vto_copy_21" 262144 (by decide)) mem_vsoftmax
  have trace59 := trace_at_source
    ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal59_exact).trans original59_shared.symm)
    fromSoftmax
  have keep_vmm_3_59 : MemoryAs s59 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame59 (by decide) mem_vmm_3
  have keep_vto_copy_6_59 : MemoryAs s59 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame59 (by decide) mem_vto_copy_6
  obtain ⟨s60, trace60, frame60, words60⟩ := runOutputOriginal60 stageModel b s59 words59 keep_vmm_3_59 (fit "vto_copy_21" 262144 (by decide)) (fit "vmm_3" 917504 (by decide)) (fit "vbmm_1" 524288 (by decide))
  have keep_vto_copy_6_60 : MemoryAs s60 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame60 (by decide) keep_vto_copy_6_59
  obtain ⟨s61, trace61, frame61, words61⟩ := runOutputOriginal61 stageModel b s60 words60 keep_vto_copy_6_60 (fit "vbmm_1" 524288 (by decide)) (fit "vto_copy_6" 1048576 (by decide)) (fit "vmm_4" 131072 (by decide))
  obtain ⟨s62, wroteOutput, words62⟩ :=
    copy_to_output primitive b s61 131072 (by decide)
      (fit "vmm_4" 131072 (by decide)) (Nat.le_refl _) (fit "out" 131072 (by decide)) words61
  have trace62 := trace_at_source
    ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal62_exact).trans original62_shared.symm)
    wroteOutput
  exact ⟨s62,trace59.concat (trace60.concat (trace61.concat (trace62))),words62⟩

#axiomsClean original_chunk6

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
