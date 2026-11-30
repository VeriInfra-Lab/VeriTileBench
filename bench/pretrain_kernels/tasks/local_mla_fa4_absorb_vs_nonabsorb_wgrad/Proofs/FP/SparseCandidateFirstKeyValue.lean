import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.FirstKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateScoreAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateValueDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.KeyPass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateAdjointNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateFirstKeyValue

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateSparseBackward (targetBody donorBody slice)
open CandidateSparseBackward.FirstKey (names)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 9500000
attribute [local irreducible] relabel
  local_mla_fa4_absorb_dx.Kernels.candidate
  local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate

private theorem slices (body : List ComputeStmt) (start first tail : Nat) :
    slice body start first ++ slice body (start + first) tail =
      slice body start (first + tail) := by
  simp only [slice, List.take_add, List.drop_drop]

set_option maxHeartbeats 1600000 in
theorem key (rest : Algebra Word) (s : State Word)
    (delta : MemoryAs s "candidate_vmul_25" 131072 (fun _ => fp zero32))
    (q : SparseCandidateCasts.WideHeads s "candidate_vto_copy_37" Bool.true) :
    ∃ t, Trace (CandidateScores.backend rest) BufferBounds.bounds (slice targetBody 512 14) s t ∧
      MemoryAs t "candidate_vto_copy_43" 196608 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  let M := CandidateScores.backend rest
  obtain ⟨a, dot, dotted⟩ := local_mla_fa4_absorb_dx.CandidateInputAdjoint.KeyPass.execute rest .first seed
    (source_memory (names := names) (by decide +kernel) delta)
    (source_memory (names := names) (by decide +kernel) q)
  obtain ⟨b, scale, scaled⟩ := CandidateAdjointNarrow.execute rest .first .keyScale a dotted
  obtain ⟨t, narrow, narrowed⟩ := CandidateAdjointNarrow.execute rest .first .key b scaled
  have layout : slice donorBody 526 4 ++ (slice donorBody 530 5 ++ slice donorBody 535 5) =
      slice donorBody 526 14 := by
    rw [slices donorBody 530 5 5, slices donorBody 526 4 10]
  have old := pin (dot.concat (scale.concat narrow)) layout
  exact ⟨relabel names t, CandidateSparseBackward.FirstKey.all M s t old,
    target_memory (names := names) (by decide +kernel) narrowed⟩

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

set_option maxHeartbeats 850000 in
theorem early (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttention.Ready s) :
    ∃ t, Trace (CandidateScores.backend rest) BufferBounds.bounds (slice targetBody 426 104) s t ∧
      MemoryAs t "candidate_vto_copy_43" 196608 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vbmm_14" 131072 (fun i => fp (SparseCandidateValueDot.valueWord i)) := by
  obtain ⟨a, adjoints, delta, p, dy, q⟩ := SparseCandidateScoreAdjoints.early rest s input
  obtain ⟨b, keyRun, k⟩ := key rest a delta q
  obtain ⟨t, valueRun, v⟩ := SparseCandidateValueDot.actual rest b
    (retain keyRun (by decide +kernel) p) (retain keyRun (by decide +kernel) dy)
  have layout : slice targetBody 426 86 ++ (slice targetBody 512 14 ++ slice targetBody 526 4) =
      slice targetBody 426 104 := by
    rw [slices targetBody 512 14 4, slices targetBody 426 86 18]
  exact ⟨t, pin (adjoints.concat (keyRun.concat valueRun)) layout,
    retain valueRun (by decide +kernel) k, v⟩

#axiomsClean key
#axiomsClean early

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateFirstKeyValue
