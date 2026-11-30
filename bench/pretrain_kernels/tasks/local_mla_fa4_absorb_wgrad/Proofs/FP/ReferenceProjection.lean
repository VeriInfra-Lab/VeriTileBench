import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceProjectionSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceProjectionSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.ReferenceProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding arithmetic bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection (executeWordsOriginal28)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared write_frame keep)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferencePrepared (configured operandModel backend_agreement)
open ReferenceProjectionSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 13000000

structure Heads (s : State Word) : Prop where
  query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  keyValue : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))

private theorem projection_layout :
    slice donorBody 89 57 ++ (slice donorBody 146 8 ++
      (slice donorBody 154 41 ++ slice donorBody 195 8)) = slice donorBody 89 114 := rfl

private theorem projection (rest : Algebra Word) (s : State Word) (packed : Prepared "" s) :
    ∃ t, Trace (model (operandModel rest)) former (slice donorBody 89 114) s t ∧ Heads t := by
  let M := operandModel rest
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryOriginal.execute (configured rest) s
    packed.tokens packed.queryWeight packed.queryGain packed.queryHeads
  have keyProjection : MemoryAs s "vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have cell := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsOriginal28 M former q
    (keep queryFrame (by decide) packed.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("vmm_2",147456)] q k := write_frame keySaved
  have projected := queryFrame.append keyFrame
  obtain ⟨n, normRun, norm, normFrame⟩ := KeyNormalization.original (configured rest) k latent
    (keep projected (by decide) packed.keyGain)
  obtain ⟨t, final, saved, values⟩ := KeyOutput.executeWordsOriginal37 M former n norm
    (keep (projected.append normFrame) (by decide) packed.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have finalFrame : Frames [("vmm_3",524288)] n t := write_frame saved
  have retained := normFrame.append finalFrame
  exact ⟨t, pin (queryRun.concat (keyRun.concat (normRun.concat final))) projection_layout,
    ⟨keep (keyFrame.append retained) (by decide) query, keep retained (by decide) latent, values⟩⟩

private abbrev prep := ReferencePreparationSource.names

private theorem port {s : State Word} {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (same : names.regions r = prep.regions r) (known : MemoryAs s r n word) :
    MemoryAs (relabel names.symm (relabel prep s)) r n word :=
  source_memory (names := names) same (target_memory (names := prep) rfl known)

private theorem prepared {s : State Word} (known : Prepared "" s) :
    Prepared "" (relabel names.symm (relabel prep s)) :=
  ⟨port (by decide +kernel) known.tokens, port (by decide +kernel) known.queryWeight,
   port (by decide +kernel) known.queryGain, port (by decide +kernel) known.queryHeads,
   port (by decide +kernel) known.keyWeight, port (by decide +kernel) known.keyGain,
   port (by decide +kernel) known.keyHeads, port (by decide +kernel) known.outputWeight⟩

private theorem merge (body : List ComputeStmt) :
    slice body 89 57 ++ slice body 146 57 = slice body 89 114 := by
  unfold slice
  rw [← List.drop_drop (i := 57) (j := 89), ← List.take_add]

structure Ready (s : State Word) : Prop where
  heads : Heads s
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
  weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 203) s t ∧ Ready t := by
  let M := arithmetic rest
  obtain ⟨p, first, known, mask⟩ := ReferencePrepared.execute rest s inputs
  let a := relabel prep p
  obtain ⟨b, ran, heads⟩ := projection rest (relabel names.symm a) (prepared known)
  have numeric : Trace M former (slice donorBody 89 114) (relabel names.symm a) b :=
    Eq.mp (congrArg (fun op => Trace op former (slice donorBody 89 114) (relabel names.symm a) b)
      (backend_agreement rest)) ran
  have projected := transfer M _ _ a b
    (merge donorBody ▸ merge targetBody ▸ join ReferenceProjectionSource.Query.correspondence
      ReferenceProjectionSource.Key.correspondence)
    (merge donorBody ▸ append (ReferenceProjectionSource.Query.bounded M) (ReferenceProjectionSource.Key.bounded M))
    numeric
  let t := relabel names b
  have atA : MemoryAs a "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) :=
    target_memory (names := prep) (by decide +kernel) mask
  have weights : MemoryAs a "vto_copy_6" 524288 (fun _ => bf plus16) :=
    target_memory (names := prep) (by decide +kernel) known.outputWeight
  exact ⟨t, concatenate_prefix (body := targetBody) (offset := 89) (count := 114) first projected,
    ⟨⟨target_memory (names := names) (by decide +kernel) heads.query,
       target_memory (names := names) (by decide +kernel) heads.latent,
       target_memory (names := names) (by decide +kernel) heads.keyValue⟩,
     local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep projected (by decide +kernel) atA,
     local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep projected (by decide +kernel) weights⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.ReferenceProjection
