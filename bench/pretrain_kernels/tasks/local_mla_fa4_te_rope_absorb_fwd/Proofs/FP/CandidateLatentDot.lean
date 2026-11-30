import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.LatentDot55
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateLatentDotBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden53
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden54
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateLatentDot

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model memory_preserve scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open BufferBounds (bounds)
open CandidateLatentDotBinding (names)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000

private abbrev limits := sourceBounds names bounds
private abbrev canonical := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private theorem bind {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace (model M) limits a s t) (same : a = b) : Trace (model M) limits b s t := same ▸ ran

attribute [local irreducible] CandidateWiden53.evaluate in
private theorem query_at (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 524288)
    (input : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord) :
    ∃ t, Trace (model M) limits (CandidateWiden53.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_22" rows LatentDot55.queryWordAt ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_22" ∨ rows ≤ i → t.mem r i = s.mem r i) := by
  let a := CandidateWiden53.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 524288 ≤ limits "candidate_vto_copy_22")
  have ran := CandidateWiden53.safe M rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, CandidateWiden53.words M rows s fit input,
    CandidateWiden53.frame M rows s⟩

attribute [local irreducible] CandidateWiden54.evaluate in
private theorem key_at (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536)
    (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (model M) limits (CandidateWiden54.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun _ => LatentDot55.latentWord) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_23" ∨ rows ≤ i → t.mem r i = s.mem r i) := by
  let a := CandidateWiden54.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 65536 ≤ limits "candidate_vto_copy_23")
  have ran := CandidateWiden54.safe M rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, CandidateWiden54.words M rows s fit input,
    CandidateWiden54.frame M rows s⟩

private theorem partition :
    ((canonical.drop 274).take 5) ++ (((canonical.drop 279).take 5) ++
      ((canonical.drop 284).take 8)) = (canonical.drop 274).take 18 := by
  have mid : ((canonical.drop 279).take 5) ++ ((canonical.drop 284).take 8) =
      (canonical.drop 279).take 13 := by
    simpa only [List.drop_drop] using (List.take_add (l := canonical.drop 279) (i := 5) (j := 8)).symm
  rw [mid]
  simpa only [List.drop_drop] using (List.take_add (l := canonical.drop 274) (i := 5) (j := 13)).symm

private theorem donor (M : Algebra Word) (s : State Word)
    (queries : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (keys : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (model M) limits ((canonical.drop 274).take 18) s t ∧
      MemoryAs t "candidate_vmm_3" 131072 (fun _ => fp scoreWord) := by
  obtain ⟨a, qa, left, leftFrame⟩ := query_at M s 524288 (Nat.le_refl _) queries
  obtain ⟨b, kb, right, rightFrame⟩ := key_at M a 65536 (Nat.le_refl _)
    (memory_preserve leftFrame (by decide) keys)
  obtain ⟨t, dot, scores, _⟩ := LatentDot55.execute M limits b
    (memory_preserve rightFrame (by decide) left) right (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, bind ((bind qa CandidateWiden53.code_exact).concat
    ((bind kb CandidateWiden54.code_exact).concat dot)) partition, scores⟩

private theorem read_source {s : State Word} {r r' : RegionName} {n : Nat} {f : Nat → Cell Word}
    (same : names.symm.regions r = r') (data : MemoryAs s r n f) :
    MemoryAs (relabel names.symm s) r' n f := by
  intro i hi
  rw [← same, relabel_mem]
  exact data i hi

theorem execute (M : Algebra Word) (s : State Word)
    (queries : MemoryAs s "candidate_vbmm_2" 1048576 AbsorbedQuery.outputWord)
    (keys : MemoryAs s "candidate_vto_copy_23" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (model M) bounds ((Kernels.candidate.surfaceBody.drop 319).take 18) s t ∧
      MemoryAs t "candidate_vmm_3" 131072 (fun _ => fp scoreWord) := by
  obtain ⟨t, ran, data⟩ := donor M (relabel names.symm s)
    (read_source (by decide +kernel) queries) (read_source (by decide +kernel) keys)
  obtain ⟨executed, safe⟩ := CandidateLatentDotBinding.bind.transfer (model M) bounds s t ran.ran ran.safe
  refine ⟨relabel names t, ⟨executed, safe⟩, ?_⟩
  intro i hi
  exact (relabel_mem names t "candidate_vmm_3" i).trans (data i hi)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateLatentDot
