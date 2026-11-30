import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormSquare
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormMean
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormEpsilon
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormInverseRoot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormNormalize
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormGain
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.KeyNormNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateKeyNorm

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model initialLatent)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude
  (keep write_frame)
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 19000000

private abbrev limits := BufferBounds.bounds

def written : List (RegionName × Nat) :=
  [("candidate_vto_copy_22", 65536), ("candidate_vpow_4", 65536), ("candidate_vmean_1", 128), ("candidate_vadd_4", 128),
   ("candidate_vrsqrt_1", 128), ("candidate_vmul_15", 65536), ("candidate_vmul_16", 65536), ("candidate_vto_copy_23", 65536)]

private theorem join_slices {M : Algebra Word} {s t u : State Word}
    {code : List ComputeStmt} (start span next : Nat)
    (first : Trace M limits ((code.drop start).take span) s t)
    (suffix : Trace M limits ((code.drop (start + span)).take next) t u) :
    Trace M limits ((code.drop start).take (span + next)) s u := by
  apply pin (first.concat suffix)
  rw [List.take_add, List.drop_drop]

attribute [local irreducible]
  SourceLayout.candidateBody
  KeyNormWiden.evaluate KeyNormSquare.evaluate KeyNormMean.evaluate KeyNormEpsilon.evaluate
  KeyNormInverseRoot.evaluate KeyNormNormalize.evaluate KeyNormGain.evaluate KeyNormNarrow.evaluate in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (model M).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (seed : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (gain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 145 |>.take 41) s t ∧
      MemoryAs t "candidate_vto_copy_23" 65536 (fun _ => bf keyLatent) ∧
      Frames written s t := by
  let p0 := KeyNormWiden.evaluate M 65536 s
  let s0 := p0.val
  have run0 : Trace (model M) limits (KeyNormWiden.code 65536).surfaceBody s s0 :=
    ⟨p0.property, KeyNormWiden.safe M 65536 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame0 : Frames [("candidate_vto_copy_22", 65536)] s s0 :=
    write_frame (KeyNormWiden.frame M 65536 s)
  have widened := KeyNormWiden.readback M 65536 s (by decide) seed
  let p1 := KeyNormSquare.evaluate M 65536 s0
  let s1 := p1.val
  have run1 : Trace (model M) limits (KeyNormSquare.code 65536).surfaceBody s0 s1 :=
    ⟨p1.property, KeyNormSquare.safe M 65536 s0 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame1 : Frames [("candidate_vpow_4", 65536)] s0 s1 :=
    write_frame (KeyNormSquare.frame M 65536 s0)
  have w1 := KeyNormSquare.readback M 65536 s0 (by decide) widened
  let p2 := KeyNormMean.evaluate M 128 s1
  let s2 := p2.val
  have run2 : Trace (model M) limits (KeyNormMean.code 128).surfaceBody s1 s2 :=
    ⟨p2.property, KeyNormMean.safe M 128 s1 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame2 : Frames [("candidate_vmean_1", 128)] s1 s2 :=
    write_frame (KeyNormMean.frame M 128 s1)
  have w2 := KeyNormMean.readback M 128 s1 (by decide) divisor w1
  let p3 := KeyNormEpsilon.evaluate M 128 s2
  let s3 := p3.val
  have run3 : Trace (model M) limits (KeyNormEpsilon.code 128).surfaceBody s2 s3 :=
    ⟨p3.property, KeyNormEpsilon.safe M 128 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame3 : Frames [("candidate_vadd_4", 128)] s2 s3 :=
    write_frame (KeyNormEpsilon.frame M 128 s2)
  have w3 := KeyNormEpsilon.readback M 128 s2 (by decide) w2
  let p4 := KeyNormInverseRoot.evaluate M 128 s3
  let s4 := p4.val
  have run4 : Trace (model M) limits (KeyNormInverseRoot.code 128).surfaceBody s3 s4 :=
    ⟨p4.property, KeyNormInverseRoot.safe M 128 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame4 : Frames [("candidate_vrsqrt_1", 128)] s3 s4 :=
    write_frame (KeyNormInverseRoot.frame M 128 s3)
  have w4 := KeyNormInverseRoot.readback M 128 s3 (by decide) w3
  let p5 := KeyNormNormalize.evaluate M 65536 s4
  let s5 := p5.val
  have run5 : Trace (model M) limits (KeyNormNormalize.code 65536).surfaceBody s4 s5 :=
    ⟨p5.property, KeyNormNormalize.safe M 65536 s4 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame5 : Frames [("candidate_vmul_15", 65536)] s4 s5 :=
    write_frame (KeyNormNormalize.frame M 65536 s4)
  have unchangedWidened := frame1.append (frame2.append (frame3.append frame4))
  have preservedWidened := keep unchangedWidened (by decide) widened
  have w5 := KeyNormNormalize.readback M 65536 s4 (by decide) preservedWidened w4
  let p6 := KeyNormGain.evaluate M 65536 s5
  let s6 := p6.val
  have run6 : Trace (model M) limits (KeyNormGain.code 65536).surfaceBody s5 s6 :=
    ⟨p6.property, KeyNormGain.safe M 65536 s5 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame6 : Frames [("candidate_vmul_16", 65536)] s5 s6 :=
    write_frame (KeyNormGain.frame M 65536 s5)
  have throughNormalize := frame0.append (frame1.append (frame2.append (frame3.append (frame4.append frame5))))
  have preservedGain := keep throughNormalize (by decide) gain
  have w6 := KeyNormGain.readback M 65536 s5 (by decide) preservedGain w5
  let p7 := KeyNormNarrow.evaluate M 65536 s6
  let s7 := p7.val
  have run7 : Trace (model M) limits (KeyNormNarrow.code 65536).surfaceBody s6 s7 :=
    ⟨p7.property, KeyNormNarrow.safe M 65536 s6 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame7 : Frames [("candidate_vto_copy_23", 65536)] s6 s7 :=
    write_frame (KeyNormNarrow.frame M 65536 s6)
  have w7 := KeyNormNarrow.readback M 65536 s6 (by decide) w6
  let exactCode := SourceLayout.candidateBody shifted
  have at155 := join_slices (code := exactCode) 145 5 5
    (pin run0 (KeyNormWiden.source shifted)) (pin run1 (KeyNormSquare.source shifted))
  have at161 := join_slices (code := exactCode) 145 10 6 at155 (pin run2 (KeyNormMean.source shifted))
  have at166 := join_slices (code := exactCode) 145 16 5 at161 (pin run3 (KeyNormEpsilon.source shifted))
  have at171 := join_slices (code := exactCode) 145 21 5 at166 (pin run4 (KeyNormInverseRoot.source shifted))
  have at176 := join_slices (code := exactCode) 145 26 5 at171 (pin run5 (KeyNormNormalize.source shifted))
  have at181 := join_slices (code := exactCode) 145 31 5 at176 (pin run6 (KeyNormGain.source shifted))
  have at186 := join_slices (code := exactCode) 145 36 5 at181 (pin run7 (KeyNormNarrow.source shifted))
  have frameAll : Frames written s s7 :=
    frame0.append (frame1.append (frame2.append (frame3.append (frame4.append (frame5.append (frame6.append (frame7)))))))
  exact ⟨s7, at186, w7, frameAll⟩

#axiomsClean join_slices
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateKeyNorm
