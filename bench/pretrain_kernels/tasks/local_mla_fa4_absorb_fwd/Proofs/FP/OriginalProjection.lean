import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalMask
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original37MatrixStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalProjection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrelude (Inputs Prepared bounds write_frame keep bind_trace)
open NormalizationWords (withKeyWidth)
open AbsorbKeyProjection (executeWordsOriginal28)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

structure Projected (s : State Word) : Prop where
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
  query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  keyValue : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

private abbrev surface := Kernels.original.surfaceBody

private theorem projection_source :
    ((surface.drop 80).take 9) ++ (((surface.drop 89).take 57) ++
      (((surface.drop 146).take 8) ++ (((surface.drop 154).take 41) ++
        ((surface.drop 195).take 8)))) = (surface.drop 80).take 123 := rfl

theorem execute_prepared (rest : Algebra Word) (s : State Word) (packed : Prepared "" s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds ((surface.drop 80).take 123)
      s t ∧ Projected t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨m, maskRun, mask, maskFrame⟩ := OriginalMask.execute rest s
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryOriginal.execute rest m
    (keep maskFrame (by decide) packed.tokens)
    (keep maskFrame (by decide) packed.queryWeight)
    (keep maskFrame (by decide) packed.queryGain)
    (keep maskFrame (by decide) packed.queryHeads)
  have prepareFrame := maskFrame.append queryFrame
  have keyProjection : MemoryAs s "vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have cell := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsOriginal28 M bounds q
    (keep prepareFrame (by decide) packed.tokens) (keep prepareFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("vmm_2",147456)] q k := write_frame keySaved
  have allPrepared := prepareFrame.append keyFrame
  obtain ⟨n, normRun, norm, normFrame⟩ := KeyNormalization.original rest k latent
    (keep allPrepared (by decide) packed.keyGain)
  have projectedFrame := allPrepared.append normFrame
  obtain ⟨t, project, projectSaved, keyValue⟩ := KeyOutput.executeWordsOriginal37 M bounds n norm
    (keep projectedFrame (by decide) packed.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have projectFrame : Frames [("vmm_3",524288)] n t := write_frame projectSaved
  let tailFrame := normFrame.append projectFrame
  refine ⟨t, bind_trace (maskRun.concat (queryRun.concat
    (keyRun.concat (normRun.concat project)))) projection_source, ?_⟩
  exact
    { mask := keep (queryFrame.append (keyFrame.append tailFrame)) (by decide) mask
      query := keep (keyFrame.append tailFrame) (by decide) query
      latent := keep tailFrame (by decide) latent
      keyValue := keyValue
      outputWeight := keep (projectedFrame.append projectFrame) (by decide) packed.outputWeight }

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (Kernels.original.surfaceBody.take 203)
      s t ∧ Projected t := by
  obtain ⟨p, loaded, packed⟩ := ProjectionOriginal.execute (withKeyWidth rest) s incoming
  obtain ⟨t, projected, observed⟩ := execute_prepared rest p packed
  have complete : surface.take 80 ++ (surface.drop 80).take 123 =
      Kernels.original.surfaceBody.take 203 := by
    exact (List.take_add (l := surface) (i := 80) (j := 123)).symm
  exact ⟨t, bind_trace (loaded.concat projected) complete, observed⟩

#axiomsClean execute_prepared
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalProjection
