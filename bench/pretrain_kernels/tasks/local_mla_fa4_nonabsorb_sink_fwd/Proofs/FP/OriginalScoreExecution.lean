import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ScoreSource

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

theorem originalScore (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ originalScorePorts → n ≤ sourceBounds originalScoreNames limits r)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0))))) :
    ∃ t, Trace (model (witnessRest rest)) limits ((Kernels.original.surfaceBody.drop 283).take 24) s t ∧
      MemoryAs t "vadd_6" 262144 (fun _ => bf positiveInf16) ∧
      (∀ (r : RegionName) (i : Nat), r ∉ originalScoreWrites.map originalScoreNames.regions → t.mem r i = s.mem r i) := by
  let seed := relabel originalScoreNames.symm s
  obtain ⟨u, ran, words0, frame⟩ :=
    original_score_prefix rest (sourceBounds originalScoreNames limits) fit seed mem_vcat mem_vcat_1 mem_vmasked_fill mem_vmm_1 mem_vmm_3
  have execution := originalScore_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel originalScoreNames u, ⟨execution.1,execution.2⟩, words0, relabel_frame frame⟩

#axiomsClean originalScore

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution
