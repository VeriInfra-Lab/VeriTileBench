import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessFront
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProject49
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProject50
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessReferenceAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model witnessRest bf witness_fits nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open ProjectionInputs (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 25000000

private abbrev body := Kernels.original.surfaceBody

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (WitnessFront.arithmetic rest) BufferBounds.bounds body s t ∧
      t.mem "out" 0 = bf nan16 := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨a, front, data⟩ := WitnessFront.original rest s inputs
  obtain ⟨b, keyRun, keyFrame, keys⟩ := ReferenceProject49.executeWords primitive BufferBounds.bounds a
    data.keyLatent data.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, valueRun, valueFrame, values⟩ := ReferenceProject50.executeWords primitive BufferBounds.bounds b
    (VeriTile.Triton.FP.NonAbsorbWideScore.memory_preserve keyFrame (by decide) data.keyLatent)
    (VeriTile.Triton.FP.NonAbsorbWideScore.memory_preserve keyFrame (by decide) data.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have retain {r : RegionName} {n : Nat} {word : Nat → Cell Word}
      (k : r ≠ "vbmm") (v : r ≠ "vbmm_1") (readback : MemoryAs a r n word) :
      MemoryAs c r n word := by
    intro i hi
    exact (valueFrame r i (Or.inl v)).trans ((keyFrame r i (Or.inl k)).trans (readback i hi))
  obtain ⟨t, tail, output⟩ := WitnessReferenceAttention.execute rest c
    (retain (by decide) (by decide) data.queryRotation)
    (retain (by decide) (by decide) data.keyRotation)
    (retain (by decide) (by decide) data.query)
    (VeriTile.Triton.FP.NonAbsorbWideScore.memory_preserve valueFrame (by decide) keys)
    values (retain (by decide) (by decide) data.outputWeights)
  have afterKeys := concatenate_prefix (body := body) (offset := 256) (count := 4) front keyRun
  have afterValues := concatenate_prefix (body := body) (offset := 260) (count := 4) afterKeys valueRun
  have whole := concatenate_prefix (body := body) (offset := 264) (count := 139) afterValues tail
  have exactSource : body.take 403 = body := rfl
  exact ⟨t, pin whole exactSource, output⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessReferenceExecution
