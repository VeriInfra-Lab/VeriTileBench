import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalMask
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original37MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk5
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original59OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original60OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SourceBinding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.OriginalPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs bounds write_frame keep bind_trace)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open NormalizationWords (withKeyWidth)
open AbsorbKeyProjection (executeWordsOriginal28)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private abbrev forward :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody

structure Projected (s : State Word) : Prop where
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
  query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  keyValue : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))

private theorem source :
    (forward.take 40 ++ (forward.drop 45).take 30) ++ (((forward.drop 80).take 9) ++
      (((forward.drop 89).take 57) ++
        (((forward.drop 146).take 8) ++
          (((forward.drop 154).take 41) ++
            ((forward.drop 195).take 8))))) =
      (forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 123)) := rfl

private theorem project (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 123))
      s t ∧ Projected t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepare, packed⟩ := ProjectionOriginal.prepare_without_output (withKeyWidth rest) s incoming
  obtain ⟨m, maskRun, mask, maskFrame⟩ := OriginalMask.execute rest p
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryOriginal.execute rest m
    (keep maskFrame (by decide) packed.tokens)
    (keep maskFrame (by decide) packed.queryWeight)
    (keep maskFrame (by decide) packed.queryGain)
    (keep maskFrame (by decide) packed.queryHeads)
  have prepareFrame := maskFrame.append queryFrame
  have keyProjection : MemoryAs p "vto_copy_3" 294912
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
  refine ⟨t, bind_trace (prepare.concat (maskRun.concat (queryRun.concat
    (keyRun.concat (normRun.concat project))))) source, ?_⟩
  exact
    { mask := keep (queryFrame.append (keyFrame.append tailFrame)) (by decide) mask
      query := keep (keyFrame.append tailFrame) (by decide) query
      latent := keep tailFrame (by decide) latent
      keyValue := keyValue }

private theorem readback_source :
    (forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 123)) ++
      (((forward.drop 203).take 35) ++ (((forward.drop 238).take 35) ++
        ((original52.surfaceBody ++ (original53.surfaceBody ++ (original54.surfaceBody ++
          (original55.surfaceBody ++ original56.surfaceBody)))) ++
          (original57.surfaceBody ++ (original58.surfaceBody ++
            (original59.surfaceBody ++ original60.surfaceBody)))))) =
      SourceBinding.originalForwardPrefix := rfl

attribute [local irreducible] runOriginal57 runOriginal58 runOriginal59 in
private theorem output_heads (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (values : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      (original57.surfaceBody ++ (original58.surfaceBody ++ (original59.surfaceBody ++ original60.surfaceBody)))
      s t ∧ MemoryAs t "vbmm_1" 262144 (fun _ => bf nan16) := by
  let reference := withKeyWidth rest
  let primitive := witnessRest reference
  let p57 := runOriginal57 primitive 262144 s
  have trace57 : Trace (model primitive) bounds original57.surfaceBody s p57.val := by
    rw [← widthOriginal57_exact]
    exact ⟨p57.property, safeOriginal57 primitive 262144 s bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have values57 := memory_preserve (frameOriginal57 primitive 262144 s) (by decide) values
  have words57 := stageWordsOriginal57 primitive 262144 s (Nat.le_refl _) scores
  let p58 := runOriginal58 primitive 262144 p57.val
  have trace58 : Trace (model primitive) bounds original58.surfaceBody p57.val p58.val := by
    rw [← widthOriginal58_exact]
    exact ⟨p58.property, safeOriginal58 primitive 262144 p57.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have values58 := memory_preserve (frameOriginal58 primitive 262144 p57.val) (by decide) values57
  have words58 := stageWordsOriginal58 reference 262144 p57.val (Nat.le_refl _) words57
  let p59 := runOriginal59 primitive 262144 p58.val
  have trace59 : Trace (model primitive) bounds original59.surfaceBody p58.val p59.val := by
    rw [← widthOriginal59_exact]
    exact ⟨p59.property, safeOriginal59 primitive 262144 p58.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have values59 := memory_preserve (frameOriginal59 primitive 262144 p58.val) (by decide) values58
  have words59 := stageWordsOriginal59 primitive 262144 p58.val (Nat.le_refl _) words58
  obtain ⟨t, trace60, _, heads⟩ := runOutputOriginal60 primitive bounds p59.val words59 values59
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, trace57.concat (trace58.concat (trace59.concat trace60)), heads⟩

private theorem score_fits : OriginalScoreFits bounds := by
  have checked : originalScorePorts.all (fun p => decide (p.2 ≤ bounds p.1)) = Bool.true := by
    decide +kernel
  intro r n listed
  exact of_decide_eq_true (List.all_eq_true.mp checked (r,n) listed)

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds SourceBinding.originalForwardPrefix s t ∧
      MemoryAs t "vbmm_1" 262144 (fun _ => bf nan16) := by
  obtain ⟨p, projected, data⟩ := project rest s incoming
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.original rest p data.query
  obtain ⟨k, keyRun, key, keyFrame⟩ := KeyRotary.original rest q
    (keep queryFrame (by decide) data.latent)
  let fixed := queryFrame.append keyFrame
  have values := keep fixed (by decide) data.keyValue
  obtain ⟨a, scored, scores, frame⟩ := original_score_prefix (withKeyWidth rest) bounds score_fits k
    (keep keyFrame (by decide) query) key (keep fixed (by decide) data.mask)
    (keep fixed (by decide) data.query) values
  have saved : MemoryAs a "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) :=
    fun off inside => (frame "vmm_3" off (by decide)).trans (values off inside)
  obtain ⟨t, headsRun, heads⟩ := output_heads rest a scores saved
  exact ⟨t, bind_trace (projected.concat (queryRun.concat (keyRun.concat (scored.concat headsRun))))
    readback_source, heads⟩

#axiomsClean project
#axiomsClean readback_source
#axiomsClean output_heads
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.OriginalPrefix
