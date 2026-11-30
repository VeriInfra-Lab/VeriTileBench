import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProject49
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.PrepareHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.FirstValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.SecondValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Project

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessReferenceAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model witnessRest bf witness_fits nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 25000000

private abbrev body := Kernels.original.surfaceBody
private abbrev donorBody := local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev names := ReferenceAttentionSource.names
private abbrev slice (code : List ComputeStmt) (first n : Nat) := (code.drop first).take n

private theorem binding51 :
    (VeriTile.Triton.FP.NonAbsorbWideScore.candidate51.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate52.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate53.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate54.surfaceBody) = slice donorBody 264 20 := rfl

private theorem binding55 :
    (VeriTile.Triton.FP.NonAbsorbWideScore.candidate55.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate56.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate57.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate58.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate59.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate60.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate61.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate62.surfaceBody) = slice donorBody 284 42 := rfl

private theorem binding63 :
    (VeriTile.Triton.FP.NonAbsorbWideScore.candidate63.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate64.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate65.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate66.surfaceBody) = slice donorBody 326 18 := rfl

private theorem binding67 :
    (VeriTile.Triton.FP.NonAbsorbWideScore.candidate67.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate68.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate69.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate70.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate71.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate72.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate73.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate74.surfaceBody) = slice donorBody 344 42 := rfl

private theorem binding75 :
    (VeriTile.Triton.FP.NonAbsorbWideScore.candidate75.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate76.surfaceBody ++
     VeriTile.Triton.FP.NonAbsorbWideScore.candidate77.surfaceBody) = slice donorBody 386 17 := rfl

private theorem suffix_layout :
    slice donorBody 264 20 ++ (slice donorBody 284 42 ++
      (slice donorBody 326 18 ++ (slice donorBody 344 42 ++ slice donorBody 386 17))) =
      slice donorBody 264 139 := rfl

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (qrot : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (krot : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (queries : MemoryAs s "vmm_1" 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0)))))
    (keys : MemoryAs s "vbmm" 262144 (fun i => bf (ReferenceProject49.outputWord i)))
    (values : MemoryAs s "vbmm_1" 262144 (fun _ => bf plus16))
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) BufferBounds.bounds (slice body 264 139) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let cap := ReferenceAttentionSource.former
  let backend := model (witnessRest (withKeyWidth rest))
  let base := withKeyWidth rest
  let start := relabel names.symm s
  have queryHeads : MemoryAs start "candidate_vmm_1" 393216
      (fun i => bf (OverflowAttention.witnessHead Bool.true (decide (i % 192 = 0)))) := by
    have original := source_memory (names := names) (by decide +kernel :
      names.regions "candidate_vmm_1" = "vmm_1") queries
    intro i hi
    have word := original i hi
    by_cases on : i % 192 = 0
    · simpa only [decide_eq_true on] using word
    · simpa only [decide_eq_false on] using word
  have keyHeads : MemoryAs start "candidate_vbmm" 262144
      (fun i => bf (OverflowAttention.witnessHead Bool.false (decide (i % 128 = 0)))) := by
    have original := source_memory (names := names) (by decide +kernel :
      names.regions "candidate_vbmm" = "vbmm") keys
    intro i hi
    have word := original i hi
    by_cases active : i % 128 = 0
    · simpa only [ReferenceProject49.outputWord, if_pos active, decide_eq_true active] using word
    · simpa only [ReferenceProject49.outputWord, if_neg active, decide_eq_false active] using word
  obtain ⟨p, prep, projected, qp, kp, qw, kw, outputWeights⟩ :=
    OverflowAttention.candidate_chunk5 base cap witness_fits start
      (source_memory (names := names) (by decide +kernel) qrot)
      (source_memory (names := names) (by decide +kernel) krot)
      queryHeads keyHeads (source_memory (names := names) (by decide +kernel) values)
      (source_memory (names := names) (by decide +kernel) weights)
  obtain ⟨a, firstLogits, projected', qp', kp', prob, weights'⟩ :=
    OverflowAttention.candidate_chunk6 base cap witness_fits p projected qp kp qw kw outputWeights
  obtain ⟨v, firstValue, projected'', heads, secondScore, weights''⟩ :=
    OverflowAttention.candidate_chunk7 base cap witness_fits a projected' qp' kp' prob weights'
  obtain ⟨e, otherValue, heads', weightsFinal⟩ :=
    OverflowAttention.candidate_chunk8 base cap witness_fits v projected'' heads secondScore weights''
  obtain ⟨t, outRun, output⟩ :=
    OverflowAttention.candidate_chunk9 base cap witness_fits e heads' weightsFinal
  have traced : Trace backend cap (slice donorBody 264 139) start t := by
    rw [← suffix_layout]
    exact (pin prep binding51).concat ((pin firstLogits binding55).concat
      ((pin firstValue binding63).concat ((pin otherValue binding67).concat (pin outRun binding75))))
  refine ⟨relabel names t, ReferenceAttentionSource.execute backend s t traced, ?_⟩
  have addr : names.regions "out" = "out" := by decide +kernel
  exact (addr ▸ relabel_mem names t "out" 0).trans output

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessReferenceAttention
