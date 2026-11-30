import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Bridge
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Scale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceTailScale

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceFrontSource

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5700000
attribute [local irreducible] Transfers

private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem layout (code : List ComputeStmt) :
    slice code 297 16 ++ (slice code 313 5 ++
      (slice code 318 21 ++ (slice code 339 15 ++ slice code 354 5))) = slice code 297 62 := by
  unfold slice
  rw [← List.drop_drop (i := 15) (j := 339), ← List.take_add]
  rw [← List.drop_drop (i := 21) (j := 318), ← List.take_add]
  rw [← List.drop_drop (i := 5) (j := 313), ← List.take_add]
  rw [← List.drop_drop (i := 16) (j := 297), ← List.take_add]

private theorem source :
    ProgramCorrespondence names (slice donorBody 297 62) (slice targetBody 297 62) :=
  layout donorBody ▸ layout targetBody ▸ join Normalize.correspondence (join Narrow.correspondence
    (join Bridge.correspondence (join Adjoint.correspondence Scale.correspondence)))

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 297 62) :=
  layout donorBody ▸ append (Normalize.bounded M) (append (Narrow.bounded M)
    (append (Bridge.bounded M) (append (Adjoint.bounded M) (Scale.bounded M))))

private theorem before_gradient_frame :
    (slice donorBody 313 5 ++ slice donorBody 318 21).all (avoids "vsoftmax") = Bool.true := by
  decide +kernel

private theorem read_scaled (t : State Word) : (relabel names t).mem "vmul_20" 0 = t.mem "vmul_20" 0 := rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16)) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 297 62) s t ∧ t.mem "vmul_20" 0 = nan := by
  let seed := relabel names.symm s
  obtain ⟨a, normalized, probabilities⟩ :=
    local_mla_fa4_hd256_absorb_wgrad.ReferenceNormalization.execute rest seed
      (source_memory (names := names) (source := "vadd_6") (by decide +kernel) scores)
  obtain ⟨b, narrowed, _⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceProbabilityCast.execute rest a probabilities
  obtain ⟨c, bridge⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceBackwardBridge.execute rest b
  have prior := narrowed.concat bridge
  have prob : c.mem "vsoftmax" 0 = fp nan32 :=
    (preserved (arithmetic rest) "vsoftmax" 0 _ before_gradient_frame a c prior.ran).trans
      (probabilities 0 (by decide))
  obtain ⟨d, differentiated, derivative⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceSoftmaxAdjoint.execute rest c prob
  obtain ⟨t, scaled, result⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceTailScale.execute rest d derivative
  have ran : Trace (arithmetic rest) former (slice donorBody 297 62) seed t :=
    pin (normalized.concat (narrowed.concat (bridge.concat (differentiated.concat scaled)))) (layout donorBody)
  exact ⟨relabel names t, transfer (arithmetic rest) _ _ s t source (bounded (arithmetic rest)) ran,
    (read_scaled t).trans result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceAdjoint
