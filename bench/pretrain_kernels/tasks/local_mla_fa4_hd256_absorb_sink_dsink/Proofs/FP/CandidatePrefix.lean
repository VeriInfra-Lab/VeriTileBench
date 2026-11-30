import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidatePrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf sixteen16 one16 queryWord witnessRest model)
open VeriTile.Triton.FP.HD256NonAbsorbScore (queryProjection queryHeads tokens projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyGammaParameter keyLatent)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev originalBody := Kernels.original.surfaceBody
private abbrev candidateBody := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def swaps : List (RegionName × RegionName) :=
  [("vadd", "candidate_vadd"),
   ("vadd_1", "candidate_vadd_1"),
   ("vmul", "candidate_vmul"),
   ("vmul_1", "candidate_vmul_1"),
   ("vmul_2", "candidate_vmul_2"),
   ("vmul_3", "candidate_vmul_3"),
   ("vmul_4", "candidate_vmul_4"),
   ("vmul_5", "candidate_vmul_5"),
   ("vmul_6", "candidate_vmul_6"),
   ("vto_copy", "candidate_vto_copy"),
   ("vto_copy_1", "candidate_vto_copy_1"),
   ("vto_copy_2", "candidate_vto_copy_2"),
   ("vto_copy_3", "candidate_vto_copy_3"),
   ("vto_copy_4", "candidate_vto_copy_4"),
   ("vto_copy_5", "candidate_vto_copy_5"),
   ("vto_copy_6", "candidate_vto_copy_6")]

def names : Renaming :=
  ⟨Equiv.refl _, swaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4",
   "parameter5", "parameter6", "vadd", "vadd_1", "vmul",
   "vmul_1", "vmul_2", "vmul_3", "vmul_4", "vmul_5",
   "vmul_6", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3",
   "vto_copy_4", "vto_copy_5", "vto_copy_6"]

private theorem capacity (r : RegionName) (present : r ∈ ports) : limits r = sourceBounds names limits r := by
  have matching : ports.all (fun p => decide (limits p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r present)

private theorem append {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem source0 :
    ProgramCorrespondence names (slice originalBody 0 20) (slice candidateBody 0 20) := by
  prove_register_correspondence

private theorem caps0 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice originalBody 0 20) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice originalBody 20 20) (slice candidateBody 20 20) := by
  prove_register_correspondence

private theorem caps1 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice originalBody 20 20) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice originalBody 40 20) (slice candidateBody 40 20) := by
  prove_register_correspondence

private theorem caps2 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice originalBody 40 20) := by
  prove_bound_transfer capacity

private theorem source3 :
    ProgramCorrespondence names (slice originalBody 60 20) (slice candidateBody 60 20) := by
  prove_register_correspondence

private theorem caps3 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice originalBody 60 20) := by
  prove_bound_transfer capacity

private theorem original_layout :
    slice originalBody 0 20 ++ (slice originalBody 20 20 ++ (slice originalBody 40 20 ++ slice originalBody 60 20)) = originalBody.take 80 := rfl

private theorem candidate_layout :
    slice candidateBody 0 20 ++ (slice candidateBody 20 20 ++ (slice candidateBody 40 20 ++ slice candidateBody 60 20)) = candidateBody.take 80 := rfl

private theorem binding : ProgramCorrespondence names (originalBody.take 80) (candidateBody.take 80) := by
  rw [← original_layout, ← candidate_layout]
  exact append source0 (append source1 (append source2 source3))

private theorem transfer (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (originalBody.take 80) := by
  rw [← original_layout]
  apply VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps0 M)
  apply VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps1 M)
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps2 M) (caps3 M)

structure Prepared (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1835008 (fun i =>
    bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)

private theorem in_donor {s : State Word} (input : ReferencePrefix.Inputs s) :
    ReferencePrefix.Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "parameter0") (by decide +kernel) input.wq,
    source_memory (names := names) (source := "parameter1") (by decide +kernel) input.gq,
    source_memory (names := names) (source := "parameter2") (by decide +kernel) input.projQ,
    source_memory (names := names) (source := "parameter3") (by decide +kernel) input.wk,
    source_memory (names := names) (source := "parameter4") (by decide +kernel) input.gk,
    source_memory (names := names) (source := "parameter5") (by decide +kernel) input.projK,
    source_memory (names := names) (source := "parameter6") (by decide +kernel) input.wo,
    source_memory (names := names) (source := "input0") (by decide +kernel) input.tokens⟩

attribute [local irreducible] relabel Kernels.original Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) limits (candidateBody.take 80) s t ∧
      Prepared t := by
  let seed := relabel names.symm s
  let M := model (projectionRest (witnessRest rest))
  obtain ⟨t, ran, p⟩ := ReferencePrefix.execute rest seed (in_donor input)
  have safe := trace M limits (sourceBounds names limits) _ (transfer _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace M limits s t ran.ran safe,
    ⟨target_memory (names := names) (target := "input0") (by decide +kernel) p.tokens,
      target_memory (names := names) (target := "candidate_vto_copy") (by decide +kernel) p.queryWeight,
      target_memory (names := names) (target := "candidate_vto_copy_1") (by decide +kernel) p.queryGain,
      target_memory (names := names) (target := "candidate_vto_copy_2") (by decide +kernel) p.queryHeads,
      target_memory (names := names) (target := "candidate_vto_copy_3") (by decide +kernel) p.keyWeight,
      target_memory (names := names) (target := "candidate_vto_copy_4") (by decide +kernel) p.keyGain,
      target_memory (names := names) (target := "candidate_vto_copy_5") (by decide +kernel) p.keyHeads,
      target_memory (names := names) (target := "candidate_vto_copy_6") (by decide +kernel) p.outputWeight⟩⟩

#axiomsClean binding
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidatePrefix
