import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.OriginalPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.OriginalBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.GradientReference
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.GradientCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.GradientStore
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.FPWitness

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model witnessRest bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open WitnessInput (sample bounds)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private abbrev primitive (rest : Algebra Word) := witnessRest (withKeyWidth rest)
abbrev arithmetic (rest : Algebra Word) := model (primitive rest)

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := arithmetic rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := arithmetic rest, pids := fun _ => 0 }

private def projectionInputs : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "input0"]

private theorem input_cells (s : State Word) (names : Renaming)
    (initial : s.mem = sample.mem)
    (same : ∀ region ∈ projectionInputs, names.regions region = region) :
    Inputs (relabel names.symm s) := by
  have memory (region : RegionName) (listed : region ∈ projectionInputs) (address : Nat) :
      (relabel names.symm s).mem region address = sample.mem region address := by
    change s.mem (names.regions region) address = _
    rw [same region listed,initial]
  constructor <;> intro address _ <;> rw [memory _ (by decide) address] <;> rfl

private theorem unchanged_inputs (names : Renaming)
    (check : projectionInputs.all (fun r => decide (names.regions r = r)) = Bool.true)
    (r : RegionName) (listed : r ∈ projectionInputs) : names.regions r = r :=
  of_decide_eq_true (List.all_eq_true.mp check r listed)

private theorem source_partition (source : List ComputeStmt) (offset : Nat)
    (fits : source.length ≤ offset + 12) :
    source.take offset ++ (((source.drop offset).take 8) ++
      ((source.drop (offset + 8)).take 4)) = source := by
  rw [show (source.drop offset).take 8 ++ (source.drop (offset + 8)).take 4 =
      (source.drop offset).take 12 by
    simpa only [List.drop_drop, Nat.add_comm 8 offset] using
      (List.take_add (l := source.drop offset) (i := 8) (j := 4)).symm]
  exact (List.take_add (l := source) (i := offset) (j := 12)).symm.trans
    (List.take_of_length_le fits)

private theorem old_source :
    Kernels.original.surfaceBody.take 312 ++ (((Kernels.original.surfaceBody.drop 312).take 8) ++
      ((Kernels.original.surfaceBody.drop 320).take 4)) = Kernels.original.surfaceBody :=
  source_partition _ 312 (by decide +kernel)

private theorem new_source :
    Kernels.candidate.surfaceBody.take 425 ++ (((Kernels.candidate.surfaceBody.drop 425).take 8) ++
      ((Kernels.candidate.surfaceBody.drop 433).take 4)) = Kernels.candidate.surfaceBody :=
  source_partition _ 425 (by decide +kernel)

private theorem original_run (rest : Algebra Word) (s : State Word) (initial : s.mem = sample.mem) :
    ∃ t, Trace (arithmetic rest) bounds Kernels.original.surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  let names := SourceBinding.originalNames
  have inputs := input_cells s names initial (unchanged_inputs names (by decide +kernel))
  obtain ⟨head, ran, words⟩ := OriginalPrefix.execute rest (relabel names.symm s) inputs
  let a := relabel names head
  have initialTrace : Trace (arithmetic rest) bounds (Kernels.original.surfaceBody.take 312) s a := by
    have safe := OriginalBounds.safe (arithmetic rest) _ ran.safe
    obtain ⟨ran, safe⟩ := SourceBinding.originalPrefix.transfer (arithmetic rest) bounds s head ran.ran safe
    exact ⟨ran, safe⟩
  have gradients : MemoryAs a "input1" 131072 (fun _ => bf plus16) := by
    intro off _
    rw [InputFrame.original_input (arithmetic rest) s a initialTrace.ran off,initial]
    rfl
  have attention : MemoryAs a "vbmm_1" 262144 (fun _ => bf nan16) :=
    target_memory (by decide +kernel) words
  obtain ⟨b, productRun, observed⟩ := GradientReference.execute_observed (primitive rest) a bounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel) gradients (fun lane => by
      apply attention
      have laneFit := lane.isLt
      omega)
  obtain ⟨t, copied, output⟩ := GradientStore.execute (primitive rest) "vmm_5" 524288 b bounds nan16
    (by decide +kernel) (by decide +kernel) observed (by decide)
  rw [GradientStore.original_code] at copied
  exact ⟨t, old_source ▸ initialTrace.concat (productRun.concat copied), output⟩

private theorem candidate_run (rest : Algebra Word) (s : State Word) (initial : s.mem = sample.mem) :
    ∃ t, Trace (arithmetic rest) bounds Kernels.candidate.surfaceBody s t ∧
      t.mem "out" 0 = bf plus16 := by
  let names := SourceBinding.candidateNames
  have inputs := input_cells s names initial (unchanged_inputs names (by decide +kernel))
  obtain ⟨head, ran, words⟩ := CandidatePrefix.execute rest (relabel names.symm s) inputs
  let a := relabel names head
  have initialTrace : Trace (arithmetic rest) bounds (Kernels.candidate.surfaceBody.take 425) s a := by
    have safe := CandidateBounds.safe (arithmetic rest) _ ran.safe
    obtain ⟨ran, safe⟩ := SourceBinding.candidatePrefix.transfer (arithmetic rest) bounds s head ran.ran safe
    exact ⟨ran, safe⟩
  have gradients : MemoryAs a "input1" 131072 (fun _ => bf plus16) := by
    intro off _
    rw [InputFrame.candidate_input (arithmetic rest) s a initialTrace.ran off,initial]
    rfl
  have attention : MemoryAs a "candidate_vbmm_3" 262144 (fun _ => bf plus16) :=
    target_memory (by decide +kernel) words
  obtain ⟨b, productRun, observed⟩ := GradientCandidate.execute_observed (primitive rest) a bounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel) gradients (fun lane => by
      apply attention
      have laneFit := lane.isLt
      omega)
  obtain ⟨t, copied, output⟩ := GradientStore.execute (primitive rest) "candidate_vmm_8" 524288 b bounds plus16
    (by decide +kernel) (by decide +kernel) observed (by decide)
  rw [GradientStore.candidate_code] at copied
  exact ⟨t, new_source ▸ initialTrace.concat (productRun.concat copied), output⟩

theorem run_witness (rest : Algebra Word) :
    ∃ l r, ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some l ∧ runSchedule [newJob rest] sample = some r ∧
      l.mem "out" 0 = bf nan16 ∧ r.mem "out" 0 = bf plus16 := by
  obtain ⟨l, left, oldOutput⟩ := original_run rest ((oldJob rest).initial sample) (by
    funext port offset
    rw [Invocation.initial_mem])
  obtain ⟨r, right, newOutput⟩ := candidate_run rest ((newJob rest).initial sample) (by
    funext port offset
    rw [Invocation.initial_mem])
  refine ⟨l,r,?_,?_,?_,?_,oldOutput,newOutput⟩
  · simpa only [scheduleSafe_singleton, Invocation.Safe, TraceSafe, oldJob] using left.safe
  · simpa only [scheduleSafe_singleton, Invocation.Safe, TraceSafe, newJob] using right.safe
  · simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, oldJob] using left.ran
  · simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, newJob] using right.ran

#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.FPWitness
