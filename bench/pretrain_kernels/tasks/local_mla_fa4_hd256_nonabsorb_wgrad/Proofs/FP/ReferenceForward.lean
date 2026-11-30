import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.InitialCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.OutputWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.KeyWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.HeadRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceFrontSource

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 9500000
set_option linter.unusedVariables false

abbrev backend (rest : Algebra Word) := projectionModel (witnessRest rest)

private abbrev front : List ComputeStmt := ReferencePrepared.code ++ slice donorBody 89 224

private theorem layout (body : List ComputeStmt) :
    slice body 89 57 ++ (slice body 146 49 ++ (slice body 195 73 ++ slice body 268 45)) =
      slice body 89 224 := by
  unfold slice
  rw [← List.drop_drop (i := 73) (j := 195), ← List.take_add]
  rw [← List.drop_drop (i := 49) (j := 146), ← List.take_add]
  rw [← List.drop_drop (i := 57) (j := 89), ← List.take_add]

private theorem prefixLayout :
    slice targetBody 0 70 ++ (slice targetBody 70 5 ++ (slice targetBody 75 9 ++
      slice targetBody 84 5)) ++ slice targetBody 89 224 = targetBody.take 313 := rfl

private theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former front (relabel names.symm s) t) :
    Trace M limits (targetBody.take 313) s (relabel names t) := by
  have early := join InitialCasts.correspondence (join OutputWeights.correspondence
    (join Mask.correspondence KeyWeights.correspondence))
  have late := join QueryProjection.correspondence (join KeyProjection.correspondence
    (join HeadRotary.correspondence Attention.correspondence))
  have earlyCaps := append (InitialCasts.bounded M) (append (OutputWeights.bounded M)
    (append (Mask.bounded M) (KeyWeights.bounded M)))
  have lateCaps := append (QueryProjection.bounded M) (append (KeyProjection.bounded M)
    (append (HeadRotary.bounded M) (Attention.bounded M)))
  rw [← prefixLayout]
  exact transfer M _ _ s t (join early (layout donorBody ▸ layout targetBody ▸ late))
    (append earlyCaps (layout donorBody ▸ lateCaps)) ran

private theorem normalize_input (s : State Word) (input : ReferencePrepared.Input s) :
    ReferencePrepared.Input (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "input0") (by decide +kernel) input.input0,
   source_memory (names := names) (source := "parameter0") (by decide +kernel) input.parameter0,
   source_memory (names := names) (source := "parameter1") (by decide +kernel) input.parameter1,
   source_memory (names := names) (source := "parameter2") (by decide +kernel) input.parameter2,
   source_memory (names := names) (source := "parameter3") (by decide +kernel) input.parameter3,
   source_memory (names := names) (source := "parameter4") (by decide +kernel) input.parameter4,
   source_memory (names := names) (source := "parameter5") (by decide +kernel) input.parameter5,
   source_memory (names := names) (source := "parameter6") (by decide +kernel) input.parameter6⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrepared.Input s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 313) s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  let b := former
  have fit : Fits b := witness_fits
  obtain ⟨s1, t1, input_input0, input_vmasked_fill, input_vto_copy, input_vto_copy_1, input_vto_copy_2,
    input_vto_copy_3, input_vto_copy_4, input_vto_copy_5, input_vto_copy_6⟩ :=
    ReferencePrepared.execute rest (relabel names.symm s) (normalize_input s input)
  obtain ⟨s2, t2, input_input0, input_vmasked_fill, input_vmm_1, input_vto_copy_3, input_vto_copy_4, input_vto_copy_5, input_vto_copy_6⟩ :=
    original_chunk2 rest b fit s1 input_input0 input_vmasked_fill input_vto_copy input_vto_copy_1 input_vto_copy_2 input_vto_copy_3 input_vto_copy_4 input_vto_copy_5 input_vto_copy_6
  obtain ⟨s3, t3, input_vmasked_fill, input_vmm_1, input_vmm_2, input_vmm_3, input_vto_copy_6⟩ :=
    original_chunk3 rest b fit s2 input_input0 input_vmasked_fill input_vmm_1 input_vto_copy_3 input_vto_copy_4 input_vto_copy_5 input_vto_copy_6
  obtain ⟨s4, t4, input_vcat, input_vcat_1, input_vmasked_fill, input_vmm_1, input_vmm_3, input_vto_copy_6⟩ :=
    original_chunk4 rest b fit s3 input_vmasked_fill input_vmm_1 input_vmm_2 input_vmm_3 input_vto_copy_6
  obtain ⟨t, t5, _, probabilities, _⟩ :=
    original_chunk5 rest b fit s4 input_vcat input_vcat_1 input_vmasked_fill input_vmm_1 input_vmm_3 input_vto_copy_6
  have afterSetup : Trace (backend rest) b (slice donorBody 89 224) s1 t :=
    pin (t2.concat (t3.concat (t4.concat t5))) (by
      simp only [List.append_assoc]
      rfl)
  exact ⟨relabel names t, transport (backend rest) s t (t1.concat afterSetup),
    target_memory (names := names) (source := "vsoftmax") (by decide +kernel) probabilities⟩

#axiomsClean transport
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.ReferenceForward
