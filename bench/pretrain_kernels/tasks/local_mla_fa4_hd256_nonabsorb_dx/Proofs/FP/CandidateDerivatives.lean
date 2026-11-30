import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.ReverseAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateQueryTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.LaterReverseSource.Upstream
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.LaterReverseSource.Reverse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.EarlierReverseSource.Reverse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.EarlierQuerySource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.LaterScatterSource.Scatter

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateDerivatives
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp MemoryAs read_fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (zero_mul_head)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open CandidateProbabilities (Ready)
open CandidateArithmetic (backend backwardRest dotRest)
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 8800000
private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (atIndex width : Nat) := (body.drop atIndex).take width

def savedPorts : List RegionName :=
  ["candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vto_copy_22", "candidate_vto_copy_25", "candidate_vgt", "candidate_vgt_1", "candidate_vbmm_1", "candidate_vto_copy_20", "candidate_vto_copy_23", "candidate_vto_copy_19", "candidate_vto_copy_6", "candidate_vto_copy_21", "candidate_vto_copy_24", "candidate_vto_copy_16", "candidate_vrsqrt", "candidate_vto_copy_18", "candidate_vrsqrt_1", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5"]

theorem carryReady {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (quiet : savedPorts.all (fun port => code.all (avoids port)) = Bool.true)
    (saved : Ready s) : Ready t := by
  have frame (r : RegionName) (hit : r ∈ savedPorts) := List.all_eq_true.mp quiet r hit
  exact ⟨keep ran (frame "candidate_vsoftmax" (by decide +kernel)) saved.earlier,
    keep ran (frame "candidate_vsoftmax_1" (by decide +kernel)) saved.later,
    keep ran (frame "candidate_vto_copy_22" (by decide +kernel)) saved.earlierWeights,
    keep ran (frame "candidate_vto_copy_25" (by decide +kernel)) saved.laterWeights,
    keep ran (frame "candidate_vgt" (by decide +kernel)) saved.earlierMask,
    keep ran (frame "candidate_vgt_1" (by decide +kernel)) saved.laterMask,
    keep ran (frame "candidate_vbmm_1" (by decide +kernel)) saved.values,
    keep ran (frame "candidate_vto_copy_20" (by decide +kernel)) saved.firstQuery,
    keep ran (frame "candidate_vto_copy_23" (by decide +kernel)) saved.secondQuery,
    keep ran (frame "candidate_vto_copy_19" (by decide +kernel)) saved.normalizedKey,
    keep ran (frame "candidate_vto_copy_6" (by decide +kernel)) saved.outputWeights,
    keep ran (frame "candidate_vto_copy_21" (by decide +kernel)) saved.firstKey,
    keep ran (frame "candidate_vto_copy_24" (by decide +kernel)) saved.secondKey,
    keep ran (frame "candidate_vto_copy_16" (by decide +kernel)) saved.queryRaw,
    keep ran (frame "candidate_vrsqrt" (by decide +kernel)) saved.queryInverse,
    keep ran (frame "candidate_vto_copy_18" (by decide +kernel)) saved.keyRaw,
    keep ran (frame "candidate_vrsqrt_1" (by decide +kernel)) saved.keyInverse,
    keep ran (frame "candidate_vto_copy" (by decide +kernel)) saved.queryProjection,
    keep ran (frame "candidate_vto_copy_1" (by decide +kernel)) saved.queryGain,
    keep ran (frame "candidate_vto_copy_2" (by decide +kernel)) saved.queryHeads,
    keep ran (frame "candidate_vto_copy_3" (by decide +kernel)) saved.keyProjection,
    keep ran (frame "candidate_vto_copy_4" (by decide +kernel)) saved.keyGain,
    keep ran (frame "candidate_vto_copy_5" (by decide +kernel)) saved.keyHeads⟩

theorem upstream (rest : Algebra Word) (s : State Word) (ready : Ready s) (g : Zero16 s "input1" 131072) :
    ∃ t, Trace (backend rest) limits (slice 378 8) s t ∧ Zero16 t "candidate_vmm_4" 524288 := by
  let n := LaterReverseSource.names
  obtain ⟨t, old, out⟩ := local_mla_fa4_hd256_nonabsorb_wgrad.CandidateBackwardSegments.upstream (backwardRest rest) (relabel n.symm s)
    (source_memory (names := n) (source := "input1") (by decide +kernel) g)
    (source_memory (names := n) (source := "candidate_vto_copy_6") (by decide +kernel) ready.outputWeights)
  rw [CandidateArithmetic.backward_model] at old
  exact ⟨_, LaterReverseSource.Upstream.transport (backend rest) s t old,
    target_memory (names := n) (source := "candidate_vmm_4") (by decide +kernel) out⟩

theorem later (rest : Algebra Word) (s : State Word) (saved : Ready s)
    (gradient : Zero16 s "candidate_vmm_4" 524288) :
    ∃ t, Trace (backend rest) limits (slice 386 37) s t ∧
      Zero16 t "candidate_vbmm_6" 262144 ∧ Zero32 t "candidate_vbmm_8" 262144 ∧
      Zero32 t "candidate_vmul_21" 131072 := by
  let n := LaterReverseSource.names
  obtain ⟨t, old, v, k, delta⟩ := ReverseAttention.execute (backwardRest rest) .later (relabel n.symm s)
    (source_memory (names := n) (source := "candidate_vto_copy_26") (by decide +kernel) saved.laterWeights)
    (source_memory (names := n) (source := "candidate_vsoftmax_1") (by decide +kernel) saved.later)
    (source_memory (names := n) (source := "candidate_vto_copy_24") (by decide +kernel) saved.secondQuery)
    (source_memory (names := n) (source := "candidate_vbmm_1") (by decide +kernel) saved.values)
    (source_memory (names := n) (source := "candidate_vmm_4") (by decide +kernel) gradient)
  rw [CandidateArithmetic.backward_model] at old
  exact ⟨_, LaterReverseSource.Reverse.transport (backend rest) s t old,
    target_memory (names := n) (source := "candidate_vbmm_6") (by decide +kernel) v,
    target_memory (names := n) (source := "candidate_vbmm_8") (by decide +kernel) k,
    target_memory (names := n) (source := "candidate_vmul_21") (by decide +kernel) delta⟩

theorem earlier (rest : Algebra Word) (s : State Word) (saved : Ready s)
    (gradient : Zero16 s "candidate_vmm_4" 524288) :
    ∃ t, Trace (backend rest) limits (slice 452 37) s t ∧
      Zero16 t "candidate_vbmm_10" 262144 ∧ Zero32 t "candidate_vbmm_12" 262144 ∧
      Zero32 t "candidate_vmul_22" 131072 := by
  let n := EarlierReverseSource.names
  obtain ⟨t, old, v, k, delta⟩ := ReverseAttention.execute (backwardRest rest) .earlier (relabel n.symm s)
    (source_memory (names := n) (source := "candidate_vto_copy_23") (by decide +kernel) saved.earlierWeights)
    (source_memory (names := n) (source := "candidate_vsoftmax") (by decide +kernel) saved.earlier)
    (source_memory (names := n) (source := "candidate_vto_copy_21") (by decide +kernel) saved.firstQuery)
    (source_memory (names := n) (source := "candidate_vbmm_1") (by decide +kernel) saved.values)
    (source_memory (names := n) (source := "candidate_vmm_4") (by decide +kernel) gradient)
  rw [CandidateArithmetic.backward_model] at old
  exact ⟨_, EarlierReverseSource.Reverse.transport (backend rest) s t old,
    target_memory (names := n) (source := "candidate_vbmm_9") (by decide +kernel) v,
    target_memory (names := n) (source := "candidate_vbmm_11") (by decide +kernel) k,
    target_memory (names := n) (source := "candidate_vmul_22") (by decide +kernel) delta⟩

theorem later_query (rest : Algebra Word) (s : State Word)
    (delta : Zero32 s "candidate_vmul_21" 131072)
    (key : MemoryAs s "candidate_vto_copy_24" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) limits (slice 423 4) s t ∧ Zero32 t "candidate_vbmm_9" 262144 := by
  have products : CandidateQueryTileWords.Products s := by
    intro i j li lj
    rw [delta i li, key j lj]
    simp only [read_fp]
    exact zero_mul_head Bool.false _
  obtain ⟨t, ran, word⟩ := CandidateQueryTileWords.execute (dotRest rest) limits s products
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources.pin ran CandidateQueryTile.source, word⟩

theorem earlier_query (rest : Algebra Word) (s : State Word) (ready : Ready s)
    (delta : Zero32 s "candidate_vmul_22" 131072) :
    ∃ t, Trace (backend rest) limits (slice 489 4) s t ∧ Zero32 t "candidate_vbmm_13" 262144 := by
  let n := EarlierQuerySource.names
  obtain ⟨t, old, word⟩ := later_query rest (relabel n.symm s)
    (source_memory (names := n) (source := "candidate_vmul_21") (by decide +kernel) delta)
    (source_memory (names := n) (source := "candidate_vto_copy_24") (by decide +kernel) ready.firstKey)
  exact ⟨_, EarlierQuerySource.Query.transport (backend rest) s t old,
    target_memory (names := n) (source := "candidate_vbmm_9") (by decide +kernel) word⟩

theorem later_scatter (rest : Algebra Word) (s : State Word)
    (values : Zero16 s "candidate_vbmm_6" 262144) (keys : Zero32 s "candidate_vbmm_8" 262144) :
    ∃ t, Trace (backend rest) limits (slice 427 15) s t ∧
      Zero16 t "candidate_vslice_backward" 524288 ∧ Zero16 t "candidate_vslice_backward_1" 524288 := by
  let n := LaterScatterSource.names
  obtain ⟨t, prior, v, k⟩ := local_mla_fa4_hd256_nonabsorb_wgrad.CandidateBackwardSegments.scatter (backwardRest rest) (relabel n.symm s)
    (source_memory (names := n) (source := "candidate_vbmm_6") (by decide +kernel) values)
    (source_memory (names := n) (source := "candidate_vbmm_8") (by decide +kernel) keys)
  rw [CandidateArithmetic.backward_model] at prior
  exact ⟨_, LaterScatterSource.Scatter.transport (backend rest) s t prior,
    target_memory (names := n) (source := "candidate_vslice_backward") (by decide +kernel) v,
    target_memory (names := n) (source := "candidate_vslice_backward_1") (by decide +kernel) k⟩

#axiomsClean carryReady
#axiomsClean upstream
#axiomsClean later
#axiomsClean earlier
#axiomsClean later_query
#axiomsClean earlier_query
#axiomsClean later_scatter
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateDerivatives
