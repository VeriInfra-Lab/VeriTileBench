import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Result
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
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

attribute [local irreducible] runCandidate75 model ComputeKernel.surfaceBody in
private theorem concatenate_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 262144) (complete : 1024 ≤ rows)
    (heads : FirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf nan16)) :
    ∃ t, Trace (model M) b (widthCandidate75 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_4" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_4" 1024 (fun _ => bf nan16) := by
  let result := runCandidate75 M rows s
  have cap := rowsFit.trans (fit "candidate_vcat_4" 262144 (by decide))
  have ran : Trace (model M) b (widthCandidate75 rows).surfaceBody s result.val :=
    ⟨result.property, safeCandidate75 M rows s b (fit "candidate_vbmm_3" 131072 (by decide))
      (fit "candidate_vbmm_5" 131072 (by decide)) rowsFit cap⟩
  exact ⟨result.val, ran, frameCandidate75 M rows s, stageWordsCandidate75 M rows s complete heads⟩

private theorem concatenate (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (heads : FirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf nan16)) :
    ∃ t, Trace (model M) b candidate75.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_4" ∨ 262144 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_4" 1024 (fun _ => bf nan16) := by
  obtain ⟨t, ran, frame, words⟩ := concatenate_at M b fit s 262144 (Nat.le_refl _) (by decide) heads
  have checked := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate75_exact) ran
  exact ⟨t, checked, frame, words⟩

attribute [local irreducible] runCandidate77 model ComputeKernel.surfaceBody in
private theorem store_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072) (positive : 0 < rows)
    (input : s.mem "candidate_vmm_3" 0 = bf nan16) :
    ∃ t, Trace (model M) b (widthCandidate77 rows).surfaceBody s t ∧ t.mem "out" 0 = bf nan16 := by
  let output := runCandidate77 M rows s
  have cap := rowsFit.trans (fit "out" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate77 rows).surfaceBody s output.val :=
    ⟨output.property, safeCandidate77 M rows s b (fit "candidate_vmm_3" 131072 (by decide)) rowsFit cap⟩
  exact ⟨output.val, ran, stageWordsCandidate77 M rows s positive input⟩

private theorem store_head (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : s.mem "candidate_vmm_3" 0 = bf nan16) :
    ∃ t, Trace (model M) b candidate77.surfaceBody s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨t, ran, word⟩ := store_at M b fit s 131072 (Nat.le_refl _) (by decide) input
  have checked := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate77_exact) ran
  exact ⟨t, checked, word⟩

theorem candidate_chunk9 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_3 : FirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf nan16))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate75.surfaceBody ++
      candidate76.surfaceBody ++
      candidate77.surfaceBody) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let primitive := witnessRest rest
  obtain ⟨s75, trace75, frame75, words75⟩ :=
    concatenate primitive b fit s mem_candidate_vbmm_3
  have keep_candidate_vto_copy_6_75 : MemoryAs s75 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame75 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s76, trace76, frame76, words76⟩ := runOutputCandidate76 primitive b s75 words75 keep_candidate_vto_copy_6_75 (fit "candidate_vcat_4" 262144 (by decide)) (fit "candidate_vto_copy_6" 524288 (by decide)) (fit "candidate_vmm_3" 131072 (by decide))
  obtain ⟨s77, trace77, words77⟩ := store_head primitive b fit s76 words76
  exact ⟨s77,trace75.concat (trace76.concat (trace77)),words77⟩

#axiomsClean candidate_chunk9

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
