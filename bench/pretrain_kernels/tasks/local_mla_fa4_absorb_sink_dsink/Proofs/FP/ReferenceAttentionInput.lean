import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original37MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceMiddleSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceAttentionInput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Prepared bounds write_frame keep bind_trace)
open NormalizationWords (withKeyWidth)
open AbsorbKeyProjection (executeWordsOriginal28)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private abbrev original :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody

private structure Projected (s : State Word) : Prop where
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
  query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  keyValue : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

private theorem projection_source :
    (original.drop 89).take 57 ++ ((original.drop 146).take 8 ++
      ((original.drop 154).take 41 ++ (original.drop 195).take 8)) =
    (original.drop 89).take 114 := rfl

private theorem project (rest : Algebra Word) (p : State Word) (packed : Prepared "" p)
    (mask : MemoryAs p "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds ((original.drop 89).take 114)
      p t ∧ Projected t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryOriginal.execute rest p
    packed.tokens packed.queryWeight packed.queryGain packed.queryHeads
  have keyProjection : MemoryAs p "vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have cell := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsOriginal28 M bounds q
    (keep queryFrame (by decide) packed.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("vmm_2",147456)] q k := write_frame keySaved
  have allPrepared := queryFrame.append keyFrame
  obtain ⟨n, normRun, norm, normFrame⟩ := KeyNormalization.original rest k latent
    (keep allPrepared (by decide) packed.keyGain)
  have projectedFrame := allPrepared.append normFrame
  obtain ⟨t, project, projectSaved, keyValue⟩ := KeyOutput.executeWordsOriginal37 M bounds n norm
    (keep projectedFrame (by decide) packed.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have projectFrame : Frames [("vmm_3",524288)] n t := write_frame projectSaved
  let tailFrame := normFrame.append projectFrame
  refine ⟨t, bind_trace (queryRun.concat (keyRun.concat (normRun.concat project))) projection_source, ?_⟩
  exact
    { mask := keep (queryFrame.append (keyFrame.append tailFrame)) (by decide) mask
      query := keep (keyFrame.append tailFrame) (by decide) query
      latent := keep tailFrame (by decide) latent
      keyValue := keyValue
      outputWeight := keep (projectedFrame.append projectFrame) (by decide) packed.outputWeight }

structure Ready (s : State Word) : Prop where
  masked : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
  rotatedQuery : MemoryAs s "vcat" 131072 (fun _ => bf plus16)
  rotatedKey : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16)
  query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  heads : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

private theorem source :
    (original.drop 89).take 114 ++ ((original.drop 203).take 35 ++
      (original.drop 238).take 35) = (original.drop 89).take 184 := rfl

private theorem donor_run (rest : Algebra Word) (s : State Word) (packed : Prepared "" s)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.backend rest)
      bounds ((original.drop 89).take 184) s t ∧ Ready t := by
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.before_key_width rest
  obtain ⟨p, projected, data⟩ := project base s packed mask
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.original base p data.query
  obtain ⟨t, keyRun, key, keyFrame⟩ := KeyRotary.original base q
    (keep queryFrame (by decide) data.latent)
  have frame := queryFrame.append keyFrame
  exact ⟨t, bind_trace (projected.concat (queryRun.concat keyRun)) source,
    ⟨keep frame (by decide) data.mask, keep keyFrame (by decide) query, key,
      keep frame (by decide) data.query, keep frame (by decide) data.keyValue,
      keep frame (by decide) data.outputWeight⟩⟩

private abbrev names := ReferenceMiddleSource.names
private abbrev arithmetic := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.backend
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds

private theorem rename_inputs {s : State Word} (p : Prepared "" s) :
    Prepared "" (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) p.tokens,
    source_memory (names := names) (by decide +kernel) p.queryWeight,
    source_memory (names := names) (by decide +kernel) p.queryGain,
    source_memory (names := names) (by decide +kernel) p.queryHeads,
    source_memory (names := names) (by decide +kernel) p.keyWeight,
    source_memory (names := names) (by decide +kernel) p.keyGain,
    source_memory (names := names) (by decide +kernel) p.keyHeads,
    source_memory (names := names) (by decide +kernel) p.outputWeight⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (packed : Prepared "" s)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (arithmetic rest) limits ((SourceLayout.original.drop 99).take 184) s t ∧ Ready t := by
  obtain ⟨t, ran, data⟩ := donor_run rest (relabel names.symm s) (rename_inputs packed)
    (source_memory (names := names) (by decide +kernel) mask)
  exact ⟨relabel names t, ReferenceMiddleSource.transport (arithmetic rest) s t ran,
    ⟨target_memory (names := names) (by decide +kernel) data.masked,
      target_memory (names := names) (by decide +kernel) data.rotatedQuery,
      target_memory (names := names) (by decide +kernel) data.rotatedKey,
      target_memory (names := names) (by decide +kernel) data.query,
      target_memory (names := names) (by decide +kernel) data.heads,
      target_memory (names := names) (by decide +kernel) data.outputWeight⟩⟩

#axiomsClean projection_source
#axiomsClean project
#axiomsClean source
#axiomsClean donor_run
#axiomsClean rename_inputs
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceAttentionInput
