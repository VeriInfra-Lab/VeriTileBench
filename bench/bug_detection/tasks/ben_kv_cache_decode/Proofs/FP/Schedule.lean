import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.OriginalBundle
import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.CandidateWords
import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.CandidateLoop
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
namespace VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.KVCacheDecode
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier model dotOracle dot_support value16 nan16 one16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 2000000

attribute [local irreducible] ComputeKernel.surfaceBody

private theorem required_bounds : 65536≤bounds "q" ∧ 65536≤bounds "k" ∧
    65536≤bounds "v" ∧ 65536≤bounds "out" := by decide +kernel

theorem original_runs (rest : Algebra Carrier) :
    ∃ left, ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] initial ∧
      runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] initial=some left ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 nan16) := by
  obtain ⟨hq,hk,hv,ho⟩ := required_bounds
  obtain ⟨left,ran,readback⟩ := original_fragment (model rest) (@dotOracle rest) (dot_support rest)
    15 32 128 (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 127) initial (value16 nan16) (original_final_word rest)
  have safe := decode_original_safety (model rest) (@dotOracle rest) (dot_support rest) bounds hq hk hv ho initial
  have linked := bind_source_trace Kernels.original (model rest) bounds initial left _
    original_instance rfl ⟨ran,safe⟩
  exact ⟨left,linked.1,linked.2,readback⟩

theorem candidate_runs (rest : Algebra Carrier) :
    ∃ right, ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] initial ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] initial=some right ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 one16) := by
  let M := model rest
  let dot : VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic.DotOracle := @dotOracle rest
  obtain ⟨hq,hk,hv,ho⟩ := required_bounds
  obtain ⟨right,ran,first⟩ := candidate_trace M dot (dot_support rest) 128 (by decide) (by decide) bounds
    hq hk hv ho initial
  have h := bind_source_trace Kernels.candidate M bounds initial right _ candidate_source (by rfl) ran
  exact ⟨right,h.1,h.2,first.trans (congrArg (Cell.mk .bf16) (decode_first_output rest))⟩

theorem words_differ : Cell.mk .bf16 (value16 nan16)≠Cell.mk .bf16 (value16 one16) := by
  intro same
  have words := congrArg (fun c : Cell Carrier=>(c.read .bf16).1) same
  exact (show nan16≠one16 by decide +kernel) words

#axiomsClean original_runs
#axiomsClean candidate_runs
#axiomsClean words_differ
end
end VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
