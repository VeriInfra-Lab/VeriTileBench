import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricPrecision
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.AngleCast

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricPrecision (code evaluate safe narrowed names)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

attribute [local irreducible] evaluate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input output : RegionName)
    (read : 8192 ≤ bounds input) (write : 8192 ≤ bounds output)
    (words : Nat → FP.Value .fp32) (data : MemoryAs s input 64 (fun i => fp (words i)))
    (registers : Nat) (body : List ComputeStmt)
    (source : ProgramCorrespondence (names registers) (code 8192 input output Bool.true).surfaceBody body) :
    ∃ t, Trace (backend rest) bounds body s t ∧
      MemoryAs t output 64 (fun i => bf (FP.cast .bf16 .ieeeValue (words i))) := by
  let model := primitive rest
  let names := names registers
  let a := relabel names.symm s
  let run := evaluate model 8192 input output Bool.true a
  have limits : sourceBounds names bounds = bounds := rfl
  have checked := safe model 8192 input output Bool.true a bounds read write
  have lowered := narrowed rest 8192 input output a (by decide) words
    (source_memory (names := names) rfl data)
  exact ⟨relabel names run.val,
    source.transfer_trace (backend rest) bounds s run.val run.property (limits.symm ▸ checked),
    target_memory (names := names) rfl lowered⟩

theorem reference_cosine :
    ProgramCorrespondence (names 27) (code 8192 "vindex" "vto_copy_14" Bool.true).surfaceBody
      ((Kernels.original.surfaceBody.drop 134).take 5) := by
  prove_register_correspondence

theorem reference_sine :
    ProgramCorrespondence (names 28) (code 8192 "vindex_1" "vto_copy_15" Bool.true).surfaceBody
      ((Kernels.original.surfaceBody.drop 139).take 5) := by
  prove_register_correspondence

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.AngleCast
