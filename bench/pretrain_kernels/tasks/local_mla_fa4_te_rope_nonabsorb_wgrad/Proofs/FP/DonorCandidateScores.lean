import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate58ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate59ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate60ScoreWords


import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardScoreDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorFirstScoresSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore
open StandardPack (Head16 Head32 keep16 keep32)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open RegisterRenaming

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
private def candidateFirstScorePorts : List (RegionName × Nat) :=
  [("candidate_vadd_6", 128), ("candidate_vbmm_2", 131072), ("candidate_vgt", 16384), ("candidate_vmasked_fill_2", 131072),
   ("candidate_vmul_19", 131072), ("candidate_vsub_2", 128), ("candidate_vto_copy_20", 196608), ("candidate_vto_copy_21", 196608)]

def candidateFirstScoreWrites : List RegionName :=
  ["candidate_vbmm_2", "candidate_vmul_19", "candidate_vadd_6", "candidate_vsub_2", "candidate_vgt", "candidate_vmasked_fill_2"]

private theorem executeCandidate56At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (words55 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model primitive) b (widthCandidate56 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_19" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_19" rows (fun a=>fp scaledScore) := by
  let t := runCandidate56 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate56 primitive rows s b (fit "candidate_vbmm_2" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_19" 131072 (by decide)))⟩,
    frameCandidate56 primitive rows s, stageWordsCandidate56 primitive rows s rowsFit words55⟩

private theorem executeCandidate56Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words55 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model primitive) b candidate56.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_19" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledScore) := by
  rw [← widthCandidate56_exact]
  exact executeCandidate56At primitive b fit s 131072 (Nat.le_refl _) words55

private theorem executeCandidate57At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128) :
    ∃ t, Trace (model primitive) b (widthCandidate57 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_6" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_6" rows (fun a=>signed ((a : Int)+128)) := by
  let t := runCandidate57 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate57 primitive rows s b rowsFit (rowsFit.trans (fit "candidate_vadd_6" 128 (by decide)))⟩,
    frameCandidate57 primitive rows s, stageWordsCandidate57 primitive rows s rowsFit⟩

private theorem executeCandidate57Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) :
    ∃ t, Trace (model primitive) b candidate57.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_6" ∨ 128 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128)) := by
  rw [← widthCandidate57_exact]
  exact executeCandidate57At primitive b fit s 128 (Nat.le_refl _)

private theorem executeCandidate58At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
    (words57 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model primitive) b (widthCandidate58 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_2" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_2" rows (fun a=>signed (a : Int)) := by
  let t := runCandidate58 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate58 primitive rows s b (fit "candidate_vadd_6" 128 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vsub_2" 128 (by decide)))⟩,
    frameCandidate58 primitive rows s, stageWordsCandidate58 primitive rows s rowsFit words57⟩

private theorem executeCandidate58Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words57 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model primitive) b candidate58.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_2" ∨ 128 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_2" 128 (fun a=>signed (a : Int)) := by
  rw [← widthCandidate58_exact]
  exact executeCandidate58At primitive b fit s 128 (Nat.le_refl _) words57

private theorem executeCandidate59At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (words58 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model primitive) b (widthCandidate59 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vgt" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vgt" rows (fun a=>predicate (causalOff a)) := by
  let t := runCandidate59 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate59 primitive rows s b (fit "candidate_vsub_2" 128 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vgt" 16384 (by decide)))⟩,
    frameCandidate59 primitive rows s, stageWordsCandidate59 primitive rows s rowsFit words58⟩

private theorem executeCandidate59Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words58 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model primitive) b candidate59.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vgt" ∨ 16384 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vgt" 16384 (fun a=>predicate (causalOff a)) := by
  rw [← widthCandidate59_exact]
  exact executeCandidate59At primitive b fit s 16384 (Nat.le_refl _) words58

private theorem executeCandidate60At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (words59 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vmul_19_59 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model primitive) b (widthCandidate60 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmasked_fill_2" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmasked_fill_2" rows (fun a=>fp (newCausalWord a)) := by
  let t := runCandidate60 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate60 primitive rows s b (fit "candidate_vgt" 16384 (by decide)) (fit "candidate_vmul_19" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmasked_fill_2" 131072 (by decide)))⟩,
    frameCandidate60 primitive rows s, stageWordsCandidate60 primitive rows s rowsFit words59 keep_candidate_vmul_19_59⟩

private theorem executeCandidate60Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words59 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vmul_19_59 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model primitive) b candidate60.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmasked_fill_2" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalWord a)) := by
  rw [← widthCandidate60_exact]
  exact executeCandidate60At primitive b fit s 131072 (Nat.le_refl _) words59 keep_candidate_vmul_19_59

private theorem score (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r) (s : State Word)
    (mem_candidate_vto_copy_20 : Head32 s "candidate_vto_copy_20" 196608 Bool.true)
    (mem_candidate_vto_copy_21 : Head32 s "candidate_vto_copy_21" 196608 Bool.false) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate55.surfaceBody ++
      candidate56.surfaceBody ++
      candidate57.surfaceBody ++
      candidate58.surfaceBody ++
      candidate59.surfaceBody ++
      candidate60.surfaceBody) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidateFirstScoreWrites → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s55, trace55, frame55, words55⟩ := StandardScoreDot.run55 primitive b s mem_candidate_vto_copy_20 mem_candidate_vto_copy_21 (fit "candidate_vto_copy_20" 196608 (by decide)) (fit "candidate_vto_copy_21" 196608 (by decide)) (fit "candidate_vbmm_2" 131072 (by decide))
  obtain ⟨s56, trace56, frame56, words56⟩ :=
    executeCandidate56Exact primitive b fit s55 words55
  obtain ⟨s57, trace57, frame57, words57⟩ :=
    executeCandidate57Exact primitive b fit s56
  have keep_candidate_vmul_19_57 : MemoryAs s57 "candidate_vmul_19" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame57 (by decide) words56
  obtain ⟨s58, trace58, frame58, words58⟩ :=
    executeCandidate58Exact primitive b fit s57 words57
  have keep_candidate_vmul_19_58 : MemoryAs s58 "candidate_vmul_19" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame58 (by decide) keep_candidate_vmul_19_57
  obtain ⟨s59, trace59, frame59, words59⟩ :=
    executeCandidate59Exact primitive b fit s58 words58
  have keep_candidate_vmul_19_59 : MemoryAs s59 "candidate_vmul_19" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame59 (by decide) keep_candidate_vmul_19_58
  obtain ⟨s60, trace60, frame60, words60⟩ :=
    executeCandidate60Exact primitive b fit s59 words59 keep_candidate_vmul_19_59
  refine ⟨s60, ((((trace55.concat trace56).concat trace57).concat trace58).concat trace59).concat trace60, words60, ?_⟩
  intro r i away
  have other (name : RegionName) (known : name ∈ candidateFirstScoreWrites) : r ≠ name :=
    fun equal => away (equal.symm ▸ known)
  calc
    s60.mem r i = s59.mem r i := frame60 r i (Or.inl (other "candidate_vmasked_fill_2" (by decide)))
    _ = s58.mem r i := frame59 r i (Or.inl (other "candidate_vgt" (by decide)))
    _ = s57.mem r i := frame58 r i (Or.inl (other "candidate_vsub_2" (by decide)))
    _ = s56.mem r i := frame57 r i (Or.inl (other "candidate_vadd_6" (by decide)))
    _ = s55.mem r i := frame56 r i (Or.inl (other "candidate_vmul_19" (by decide)))
    _ = s.mem r i := frame55 r i (Or.inl (other "candidate_vbmm_2" (by decide)))

#axiomsClean score



private abbrev former := DonorFirstScoresSource.former
private abbrev body := DonorFirstScoresSource.target
private abbrev old := DonorFirstScoresSource.donor
private abbrev caps := DonorFirstScoresSource.limits
private abbrev names := DonorFirstScoresSource.names
private abbrev slice (xs : List ComputeStmt) (start n : Nat) := (xs.drop start).take n

private theorem first_binding :
    (candidate53.surfaceBody ++ (candidate54.surfaceBody ++
    (candidate55.surfaceBody ++ candidate56.surfaceBody ++ candidate57.surfaceBody ++
     candidate58.surfaceBody ++ candidate59.surfaceBody ++ candidate60.surfaceBody))) =
    slice old 274 36 := by rfl

theorem at_query {s : State Word} {m : Renaming} {p q : RegionName} {n : Nat} {side : Bool}
    (port : m.regions p = q) (data : Head16 s p n side) : Head16 (relabel m s) q n side := by
  intro i inside
  have read := relabel_mem m s p i
  rw [port] at read
  rw [read]
  exact data i inside

theorem at_wide {s : State Word} {m : Renaming} {p q : RegionName} {n : Nat} {side : Bool}
    (port : m.regions p = q) (data : Head32 s p n side) : Head32 (relabel m s) q n side := by
  intro i inside
  have read := relabel_mem m s p i
  rw [port] at read
  rw [read]
  exact data i inside

attribute [local irreducible] relabel in
theorem first (rest : Algebra Word) (s : State Word)
    (query : Head16 s "candidate_vcat_2" 393216 Bool.true)
    (key : Head16 s "candidate_vcat_3" 393216 Bool.false) :
    ∃ t, Trace (Models.candidateBackend rest) caps (slice body 274 36) s t ∧
      Head32 t "candidate_vto_copy_21" 196608 Bool.true ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) := by
  let cfg := VeriTile.Triton.FP.HD256NonAbsorbScore.projectionRest
    (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
      (local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured (Models.candidateDonor rest)))
  let M := witnessRest cfg
  let init := relabel names.symm s
  obtain ⟨a, qa, q⟩ := StandardWiden.stage_53 M former init
    (at_query (m := names.symm) (by decide +kernel) query) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, kb, k⟩ := StandardWiden.stage_54 M former a
    (keep16 qa (by decide +kernel) (at_query (m := names.symm) (by decide +kernel) key))
    (by decide +kernel) (by decide +kernel)
  obtain ⟨t, scores, words, _⟩ := score cfg former (covered (by decide +kernel)) b
    (keep32 kb (by decide +kernel) q) k
  have checked : Trace
      (local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.backend (Models.candidateDonor rest))
      former (slice old 274 36) init t := pin (qa.concat (kb.concat scores)) first_binding
  rw [Models.candidate_donor rest] at checked
  exact ⟨relabel names t, DonorFirstScoresSource.execute (Models.candidateBackend rest) s t checked,
    at_wide (m := names) (by decide +kernel) (keep32 (kb.concat scores) (by decide +kernel) q),
    target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean first

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores
