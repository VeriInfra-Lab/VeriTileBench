import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferencePreparationSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceGuardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceMaskSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceKeySource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceReverseSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive withSincos)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun (Values)
open local_mla_fa4_nonabsorb_varlen_wgrad
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 12500000
attribute [local irreducible] relabel

private abbrev cfg (rest : Algebra Word) := withKeyWidth (Models.referenceSeed rest)
private abbrev body := Kernels.original.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev slice (prog : List ComputeStmt) (i n : Nat) := (prog.drop i).take n
private abbrev p := ReferencePreparationSource.names
private abbrev g := ReferenceGuardSource.names
private abbrev k := ReferenceKeySource.names
private abbrev n := ReferenceProjectionSource.names
private abbrev r := ReferenceReverseSource.names

private theorem at_input {s : State Word} (input : Inputs s) : Inputs (relabel p.symm s) :=
  ⟨source_memory (names := p) (by decide +kernel) input.input,
   source_memory (names := p) (by decide +kernel) input.queryProjection,
   source_memory (names := p) (by decide +kernel) input.queryGain,
   source_memory (names := p) (by decide +kernel) input.queryHeads,
   source_memory (names := p) (by decide +kernel) input.keyProjection,
   source_memory (names := p) (by decide +kernel) input.keyGain,
   source_memory (names := p) (by decide +kernel) input.keyHeads,
   source_memory (names := p) (by decide +kernel) input.outputWeight⟩

private theorem guard_layout : slice body 75 69 ++ slice body 144 9 = slice body 75 78 := by
  simp only [slice, ← List.drop_drop (i := 69) (j := 75), ← List.take_add]

private theorem guard (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (Models.referenceBackend rest) bounds (slice body 75 78) s t ∧ Values t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let M := Models.referenceBackend rest
  obtain ⟨a, ar, trig⟩ := local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceAngles.execute (cfg rest) (relabel g.symm s)
  let a' := relabel g a
  have checked := ReferenceGuardSource.Part2.execute M s a ar
  let m := ReferenceMaskSource.names
  obtain ⟨b, mr, mask, _⟩ := local_mla_fa4_absorb_fwd.OriginalMask.execute
    (Models.angles (cfg rest)) (relabel m.symm a')
  change Trace (VeriTile.Triton.FP.NonAbsorbWideScore.model
    (VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest
      (withKeyWidth (AngleWords.profile (withKeyWidth (withSincos (Models.referenceSeed rest)))))))
    ReferenceMaskSource.former (ReferenceMaskSource.slice ReferenceMaskSource.donor 80 9)
    (relabel m.symm a') b at mr
  rw [AngleWords.width_profile (withSincos (Models.referenceSeed rest))] at mr
  have maskTrace : Trace M ReferenceMaskSource.former
      (ReferenceMaskSource.slice ReferenceMaskSource.donor 80 9) (relabel m.symm a') b := mr
  have masked := ReferenceMaskSource.Slice.execute M a' b maskTrace
  exact ⟨relabel m b, pin (checked.concat masked) guard_layout,
    ⟨keep masked (by decide +kernel) (target_memory (names := g) (by decide +kernel) trig.cos),
     keep masked (by decide +kernel) (target_memory (names := g) (by decide +kernel) trig.sin)⟩,
    target_memory (names := m) (by decide +kernel) mask⟩

private theorem move_port {s t : State Word} {M : Algebra Word}
    {prog : List ComputeStmt} {port : RegionName} {size : Nat} {word : Nat → Cell Word}
    (x : Trace M bounds prog (relabel p s) t)
    (name : n.regions port = p.regions port)
    (frame : prog.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids (p.regions port)) = Bool.true)
    (data : MemoryAs s port size word) :
    MemoryAs (relabel n.symm t) port size word :=
  source_memory (names := n) name (keep x frame (target_memory (names := p) rfl data))

private theorem after_layout :
    slice ReferenceProjectionSource.donor 158 114 ++
      (slice ReferenceProjectionSource.donor 272 70 ++ slice ReferenceProjectionSource.donor 342 40)
      = slice ReferenceProjectionSource.donor 158 224 := rfl

private theorem end_layout : slice body 382 67 = body.drop 382 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (Models.referenceBackend rest) bounds body s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := Models.referenceBackend rest
  obtain ⟨a, initial, ready, out⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceProjection.execute
    (cfg rest) (relabel p.symm s) (at_input input)
  let a' := relabel p a
  have prepRun := ReferencePreparationSource.execute M s a initial
  obtain ⟨b, angles, trig, mask⟩ := guard rest a'
  have keyWord := keep angles (by decide +kernel)
    (target_memory (names := p) (by decide +kernel : p.regions "vmul_5" = "vmul_5") ready.keyHeads)
  obtain ⟨c, cast, narrowed⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords.key_cast (cfg rest) (relabel k.symm b)
    (source_memory (names := k) (by decide +kernel) keyWord)
  let c' := relabel k c
  have castRun := ReferenceKeySource.Slice.execute M b c cast
  have late := angles.concat castRun
  have trig' : Values (relabel n.symm c') :=
    ⟨source_memory (names := n) (by decide +kernel) (keep castRun (by decide +kernel) trig.cos),
     source_memory (names := n) (by decide +kernel) (keep castRun (by decide +kernel) trig.sin)⟩
  have data : DonorReferenceProjection.Prepared (relabel n.symm c') :=
    ⟨source_memory (names := n) (by decide +kernel) (keep castRun (by decide +kernel) mask),
     move_port late (by decide +kernel) (by decide +kernel) ready.input,
     move_port late (by decide +kernel) (by decide +kernel) ready.queryProjection,
     move_port late (by decide +kernel) (by decide +kernel) ready.queryGain,
     move_port late (by decide +kernel) (by decide +kernel) ready.queryHeads,
     move_port late (by decide +kernel) (by decide +kernel) ready.keyProjection,
     move_port late (by decide +kernel) (by decide +kernel) ready.keyGain,
     source_memory (names := n) (by decide +kernel : n.regions "vto_copy_5" = "vto_copy_20")
       (target_memory (names := k) (by decide +kernel) narrowed),
     move_port late (by decide +kernel) (by decide +kernel) out⟩
  obtain ⟨d, projected, projections⟩ := DonorReferenceProjection.execute (Models.referenceSeed rest)
    (relabel n.symm c') data
  have trigAtD : Values d :=
    ⟨keep projected (by decide +kernel) trig'.cos, keep projected (by decide +kernel) trig'.sin⟩
  obtain ⟨e, rotated, words⟩ := local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotation.execute
    (primitive (cfg rest)) d projections trigAtD
  obtain ⟨f, attended, probability⟩ := DonorReferenceAttention.execute
    (Models.angles (cfg rest)) e words
  let f' := relabel n f
  have front := ReferenceProjectionSource.execute M c' f (pin (projected.concat (rotated.concat attended)) after_layout)
  have atF : (relabel r.symm f').mem "vsoftmax" 0 = fp VeriTile.Triton.FP.FA4MLA.nan32 := by
    exact (relabel_mem r.symm f' "vsoftmax" 0).trans
      ((relabel_mem n f "vsoftmax" 0).trans probability)
  obtain ⟨t, reverse, finalWord⟩ := DonorReferenceTail.execute (Models.referenceDonor rest)
    (relabel r.symm f') atF
  rw [Models.reference_donor rest] at reverse
  have lastRun := ReferenceReverseSource.execute M f' t (pin reverse (by rfl))
  have at75 : Trace M bounds (body.take 75) s a' := prepRun
  have at153 := concatenate_prefix (body := body) (offset := 75) (count := 78) at75 angles
  have at158 := concatenate_prefix (body := body) (offset := 153) (count := 5) at153 castRun
  have at382 := concatenate_prefix (body := body) (offset := 158) (count := 224) at158 front
  exact ⟨relabel r t, concatenate_tail (body := body) (offset := 382) at382 (pin lastRun end_layout),
    (relabel_mem r t "out" 0).trans finalWord⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.ReferenceExecution
